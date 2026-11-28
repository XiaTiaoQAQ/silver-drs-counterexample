"""Verify the two zero initial slopes test and reconstruct a fixed-point violation.

Input JSON keys are k, L, b, f and g. First rows are the queried rows, the
terminal row, and the comparison row. Second rows are the queried rows,
followed by a comparison row with only a value. Other rows specify gradient,
slope, value, as in tangent_witness.py. Scalars are integers or [a,b,d].
"""
from argparse import ArgumentParser
from dataclasses import dataclass
import json
from pathlib import Path

from exact import ONE, ZERO, Q2, dot, silver_steps
from shadow_hull import add
from tangent_witness import interpolates, magnitude, parse_rows, scalar, scaled, sub


@dataclass(frozen=True)
class Support:
    time: Q2
    position: list
    gradient: list | None
    slope: Q2
    value: Q2


def positions(steps, L, b, first, second, comparison):
    mass = ONE + sum(steps, ZERO)
    if not L.positive() or any(not h.positive() for h in steps):
        raise ValueError("The smoothness cap and every step must be positive")
    if len(first) != len(steps)+3 or len(second) != len(steps)+1:
        raise ValueError("Incorrect number of support records")
    zero = scaled(b, ZERO)
    if any(v != zero or d != ZERO for v, d, _ in (first[0], second[0])):
        raise ValueError("Both initial gradients and time slopes must vanish")
    w, hsum = zero, ZERO
    fs, gs = [], []
    for i, ((p, alpha, av), (q, beta, bv)) in enumerate(zip(first[:-2], second, strict=True)):
        fs.append(Support(-hsum/mass, sub(w, scaled(p, ONE+ONE/L)), p, alpha, av))
        y = sub(sub(w, scaled(p, 2)), q)
        gs.append(Support(-(hsum+ONE)/mass, y, q, beta, bv))
        if i < len(steps):
            w = sub(w, scaled(add(p, q), steps[i]))
            hsum += steps[i]
    t, at, ft = first[-2]
    m, am, fm = first[-1]
    fs.extend([Support(-ONE, sub(y, scaled(t, ONE/L)), t, at, ft),
               Support(Q2(-2), b, m, am, fm)])
    gs.append(Support(Q2(-2), add(b, scaled(m, ONE/L)), None, ZERO, comparison))
    return fs, gs


def gaps(rows):
    for j, source in enumerate(rows):
        if source.gradient is None:
            continue
        for i, target in enumerate(rows):
            if i != j:
                yield (target.value-source.value-source.slope*(target.time-source.time)
                       - dot(source.gradient, sub(target.position, source.position)))


def score(steps, L, fs, gs):
    s = ONE + sum(steps, ZERO)
    t, m = fs[-2], fs[-1]
    weighted = sum((h*(a.slope+b.slope) for h,a,b in
                    zip(steps, fs[:-3], gs[:-2], strict=True)), ZERO)
    cost = add(m.position, scaled(m.gradient, ONE+ONE/L))
    return (t.value+gs[-2].value-m.value-gs[-1].value
            + (dot(t.gradient,t.gradient)-dot(m.gradient,m.gradient))/(2*L)
            + (m.slope-weighted-2*fs[-3].slope-gs[-2].slope)/s-dot(cost,cost)/(4*s))


def regularize(rows, delta, center):
    return [(r.gradient, r.slope+delta*(r.time-center), r.value+delta*(r.time-center)*(r.time-center)/2)
            for r in rows]


def realize(L, steps, fs, gs, radius):
    s = ONE + sum(steps, ZERO)
    b = fs[-1].position+[ZERO]
    q = scaled(b[:-1], ZERO)+[radius]
    def extend(r):
        return (r.gradient+[r.slope/(s*radius)], r.slope, r.value)
    f, g = positions(steps,L,b,[extend(r) for r in fs],[extend(r) for r in gs[:-1]],gs[-1].value)
    def point(r):
        return add(r.position, scaled(q, s*r.time))
    fdata = [(add(point(r), scaled(r.gradient, ONE/L)), r.gradient,
              r.value+dot(r.gradient,r.gradient)/(2*L)) for r in f]
    gdata = [(point(r), add(r.gradient,q), r.value+dot(q,point(r))) for r in g[:-1]]
    a = point(g[-1])
    if a != fdata[-1][0]:
        raise ArithmeticError("Comparison points do not coincide")
    # At the target-only comparator the largest queried plane gives the true value.
    active = gdata[0]
    best = active[2]+dot(active[1],sub(a,active[0]))
    for x,v,c in gdata[1:]:
        value = c+dot(v,sub(a,x))
        if (value-best).positive():
            active, best = (x,v,c), value
    if (best-g[-1].value-dot(q,a)).positive():
        return None
    gdata.append((a, active[1], best))
    if not interpolates(fdata,L) or not interpolates(gdata,None):
        return None
    m = fdata[-1][1]
    w = scaled(b,ZERO)
    for i,((x,p,_),(y,v,_)) in enumerate(zip(fdata[:-2],gdata[:-1],strict=True)):
        if sub(w,p) != x or sub(sub(x,p),v) != y:
            raise ArithmeticError("The actual proximal equation failed")
        if i < len(steps):
            w = sub(w,scaled(sub(x,y),steps[i]))
    if gdata[0][1] != q or fdata[-2][0] != gdata[-2][0]:
        raise ArithmeticError("Incorrect first subgradient or terminal point")
    displacement = add(a,m)
    excess = fdata[-2][2]+gdata[-2][2]-fdata[-1][2]-best-dot(displacement,displacement)/(4*s)
    return (excess,fdata,gdata) if excess.positive() else None


def fixed_point(steps,L,f,g):
    s = ONE + sum(steps,ZERO)
    a,m,fa = f[-1]
    ga = g[-1][2]
    zero = scaled(a,ZERO)
    start = scaled(add(a,m),-ONE)
    centered = [v-ga+dot(m,sub(x,a)) for x,_,v in g[:-1]]
    c = ONE+sum((magnitude(v) for v in centered),ZERO)/s
    w = start+[2*s*c]
    sq = dot(w,w)
    star = (zero+[ZERO],zero+[ZERO],ZERO)
    fs,gs = [star],[star]
    for i,((x,p,fx),(y,q,_),gy) in enumerate(zip(f[:-2],g[:-1],centered,strict=True)):
        xs,ys = sub(x,a)+[w[-1]],sub(y,a)+[w[-1]-c]
        ps,qs = sub(p,m)+[ZERO],add(q,m)+[c]
        if sub(w,ps) != xs or sub(sub(xs,ps),qs) != ys:
            raise ArithmeticError("The lifted proximal equation failed")
        fs.append((xs,ps,fx-fa-dot(m,sub(x,a))))
        gs.append((ys,qs,gy+c*ys[-1]))
        if i<len(steps):
            w=sub(w,scaled(sub(xs,ys),steps[i]))
    y,t,fy = f[-2]
    fs.append((ys,sub(t,m)+[ZERO],fy-fa-dot(m,sub(y,a))))
    if not interpolates(fs,L) or not interpolates(gs,None):
        raise ArithmeticError("The purported centered instance fails interpolation")
    return fs[-1][2]+gs[-1][2]-sq/(4*s)


def check(steps,L,b,f,g,target):
    fs,gs = positions(steps,L,b,f,g,target)
    if any((-v).positive() for rows in (fs,gs) for v in gaps(rows)):
        raise ValueError("A prescribed supporting plane exceeds a target value")
    initial = score(steps,L,fs,gs)
    if not initial.positive():
        return initial,None
    s = ONE+sum(steps,ZERO)
    def perturb(delta):
        left = regularize(fs,delta,ZERO)
        right = regularize(gs,delta,-ONE/s)
        return positions(steps,L,b,left,right[:-1],right[-1][2])
    slope = score(steps,L,*perturb(ONE))-initial
    fs,gs = perturb(initial/(2*(ONE+magnitude(slope))))
    if not score(steps,L,fs,gs).positive() or any(
            not g.positive() for rows in (fs,gs) for g in gaps(rows)):
        raise ArithmeticError("Strictification failed")
    radius = ONE
    while True:
        candidate = realize(L,steps,fs,gs,radius)
        if candidate:
            excess,ff,gg = candidate
            if fixed_point(steps,L,ff,gg) != excess:
                raise ArithmeticError("The minimizer lift changed the signed comparison gap")
            return initial,(radius,excess)
        radius *= 2


def self_test():
    def control(h,invalid=False):
        s = ONE+h
        record = lambda v: ([v],s*v/3,ZERO)
        f = [record(ZERO),record(-h/9),record(-ONE/6-h/18),record(-ONE/12)]
        if invalid:
            f[1] = (f[1][0],f[1][1],-ONE)
        return check([h],ONE/2,[2*s/3],f,[record(ZERO),record(ZERO)],ZERO)
    initial,hit = control(Q2(12))
    if 52*initial != Q2(155)/16 or hit is None or not hit[1].positive():
        raise ArithmeticError("Failed to reconstruct the nonsilver positive control")
    if control(silver_steps(1)[0])[1] is not None:
        raise ArithmeticError("Unexpected crossing on the silver control")
    try:
        control(Q2(12),True)
    except ValueError as error:
        if "supporting plane" not in str(error):
            raise
    else:
        raise ArithmeticError("Accepted a corrupted support value")
    print("Exact scaled comparison excess 155/16 recovered for relaxation 12.")
    print("Both proximal recurrences and the strict fixed-point excess verified at R =",hit[0].triple())
    print("The silver control and inconsistent-support rejection passed.")


def main():
    parser=ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--witness",type=Path)
    mode.add_argument("--self-test",action="store_true")
    args=parser.parse_args()
    if args.self_test:
        self_test()
        return
    data=json.loads(args.witness.read_text())
    k,L=data["k"],scalar(data["L"])
    if type(k) is not int or k<1 or not L.positive() or not (Q2(-1,2)-L).positive():
        raise ValueError("Use k >= 1 and 0 < L < 2 sqrt(2)-1 for Conjecture 5.6")
    b=[scalar(x) for x in data["b"]]
    n=2**k
    initial,hit=check(silver_steps(k),L,b,parse_rows(data["f"],n+2,len(b)),
                      parse_rows(data["g"][:-1],n,len(b)),scalar(data["g"][-1]["value"]))
    print("Exact signed comparison test =",initial.triple())
    if hit:
        print("Verified original fixed-point counterexample. R =",hit[0].triple(),"excess =",hit[1].triple())


if __name__=="__main__":
    main()

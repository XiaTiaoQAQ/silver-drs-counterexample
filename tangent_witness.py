"""Lift a strict tangent violation to an exact finite Douglas--Rachford counterexample.

JSON scalar entries are integers or [a,b,d] for (a+b*sqrt(2))/d. Specify
k, L, w0, and two arrays f and g (no star rows). Each row has a vector
'gradient' and scalars 'slope' and 'value'. The last f row is at the last y. For --prefix, supply equally long f and g
lists, omit k and the axial slopes, and use the actual query values.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
import json
from pathlib import Path

from exact import ONE, ZERO, Q2, dot, silver_steps


def scalar(entry):
    return Q2(entry) if type(entry) is int else Q2(*entry)


def sub(u, v):
    return [a - b for a, b in zip(u, v, strict=True)]


def scaled(u, a):
    return [a * x for x in u]


def magnitude(a):
    return -a if (-a).positive() else a


@dataclass
class Sample:
    time: Q2
    z: list
    grad: list
    slope: Q2
    value: Q2
    shift: Q2


def parse_rows(rows, count, dimension):
    if len(rows) != count:
        raise ValueError(f"Expected {count} sample rows")
    result = []
    for row in rows:
        if len(row["gradient"]) != dimension:
            raise ValueError("Gradient dimension differs from the initial point")
        result.append(([scalar(a) for a in row["gradient"]],
                       scalar(row["slope"]), scalar(row["value"])))
    return result


def samples(h, w0, f, g, delta):
    mass = ONE + sum(h, ZERO)
    w, time, shift = w0, Q2(2), ZERO
    star = Sample(ZERO, scaled(w0, ZERO), scaled(w0, ZERO), ZERO, ZERO, ZERO)
    fs, gs = [star], [star]

    def at(t, z, row, axial):
        p, alpha, a = row
        return Sample(t, z, p, alpha + delta*t, a + delta*t*t/2, axial)

    for i, grow in enumerate(g):
        p, alpha, _ = f[i]
        q, beta, _ = grow
        yt = time - ONE/mass
        ax, by = alpha + delta*time, beta + delta*yt
        x, xs = sub(w, p), shift - ax
        y, ys = sub(sub(x, p), q), xs - ax - by
        fs.append(at(time, x, f[i], xs))
        gs.append(at(yt, y, grow, ys))
        if i < len(h):
            w = sub(sub(w, scaled(p, h[i])), scaled(q, h[i]))
            time -= h[i]/mass
            shift -= h[i]*(ax+by)
    fs.append(at(ONE, y, f[-1], ys))
    excess = fs[-1].value + gs[-1].value + ys/mass - dot(w0, w0)/(4*mass)
    return fs, gs, excess


def active_gaps(fs, gs, L):
    for data, smooth in ((fs, True), (gs, False)):
        for j, b in enumerate(data):
            if not smooth and j == 0:
                continue
            for i, a in enumerate(data):
                if i == j:
                    continue
                diff = sub(a.grad, b.grad)
                gap = (a.value - b.value - b.slope*(a.time-b.time)
                       - dot(b.grad, sub(a.z, b.z)))
                yield gap - dot(diff, diff)/(2*L) if smooth else gap


def zero_start(h, w0, fs, gs):
    """Shear away the transverse initial vector while preserving every active gap."""
    mass = ONE + sum(h, ZERO)
    v = scaled(w0, ONE/2)
    offset = dot(v, v)/mass
    f = [(a.grad, a.slope+dot(a.grad, v), a.value) for a in fs[1:]]
    g = [(sub(a.grad, scaled(v, ONE/mass)), a.slope+dot(a.grad, v)-offset,
          a.value-dot(v, a.z)/mass) for a in gs[1:]]
    return scaled(w0, ZERO), f, g


def concrete(data, eps, mass, smooth):
    out = []
    for i, a in enumerate(data):
        u = eps*eps
        t = a.time + u*a.shift
        z = [t] + scaled(a.z, eps)
        p = [u*a.slope + (ONE/mass if i and not smooth else ZERO)] + scaled(a.grad, eps)
        value = u*a.value + (ZERO if smooth else t/mass)
        out.append((z, p, value))
    return out


def interpolates(data, smoothness):
    for i, (x, p, fx) in enumerate(data):
        for j, (y, q, fy) in enumerate(data):
            if i == j:
                continue
            excess = fx - fy - dot(q, sub(x, y))
            if smoothness is not None:
                diff = sub(p, q)
                excess -= dot(diff, diff)/(2*smoothness)
            if (-excess).positive():
                return False
    return True


def lift(h, L, w0, f, g):
    if not L.positive() or any(not a.positive() for a in h):
        raise ValueError("The lift requires positive steps and smoothness")
    mass = ONE + sum(h, ZERO)
    fs, gs, initial = samples(h, w0, f, g, ZERO)
    if not initial.positive():
        raise ValueError("The proposed signed excess is not strictly positive")
    if any((-gap).positive() for gap in active_gaps(fs, gs, L)):
        raise ValueError("The proposed slopes or values violate tangent interpolation")
    w0, f, g = zero_start(h, w0, fs, gs)
    new_fs, new_gs, new_gap = samples(h, w0, f, g, ZERO)
    if new_gap != initial or any(a != b for a, b in zip(
            active_gaps(fs, gs, L), active_gaps(new_fs, new_gs, L), strict=True)):
        raise ArithmeticError("The zero-start shear failed to preserve the tangent problem")
    _, _, shifted = samples(h, w0, f, g, ONE)
    delta = initial/(2*(ONE + magnitude(shifted-initial)))
    fs, gs, margin = samples(h, w0, f, g, delta)
    if not margin.positive() or any(not gap.positive() for gap in active_gaps(fs, gs, L)):
        raise ArithmeticError("Strict interpolation after regularization failed")
    eps = ONE
    while True:
        fdata, gdata = concrete(fs, eps, mass, True), concrete(gs, eps, mass, False)
        if interpolates(fdata, L) and interpolates(gdata, None):
            break
        eps /= 2
    w = [Q2(2)] + scaled(w0, eps)
    radius_sq = dot(w, w)
    for i, ((x, p, _), (y, q, _)) in enumerate(zip(fdata[1:-1], gdata[1:], strict=True)):
        if sub(w, p) != x or sub(sub(x, p), q) != y:
            raise ArithmeticError("Proximal equation failed in the full-dimensional trace")
        if i < len(h):
            w = sub(w, scaled(sub(x, y), h[i]))
    excess = fdata[-1][2] + gdata[-1][2] - radius_sq/(4*mass)
    if excess != eps*eps*margin or not excess.positive() or fdata[-1][0] != gdata[-1][0]:
        raise ArithmeticError("The original objective failed the signed-excess identity")
    return eps, delta, excess, fdata, gdata


def prefix_margin(h, L, w0, f, g):
    """Validate centered finite interpolation and return the excess in (20)."""
    zero = scaled(w0, ZERO)
    fdata, gdata = [(zero, zero, ZERO)], [(zero, zero, ZERO)]
    reward = ZERO
    w = w0
    for hi, (p, fv), (q, gv) in zip(h, f, g, strict=True):
        x = sub(w, p)
        y = sub(sub(x, p), q)
        fdata.append((x, p, fv))
        gdata.append((y, q, gv))
        reward += 2*hi*(dot(p, x)-fv-dot(p, p)/(2*L) + dot(q, y)-gv)
        w = sub(w, scaled(sub(x, y), hi))
    if not interpolates(fdata, L) or not interpolates(gdata, None):
        raise ValueError("Prefix samples violate centered convex interpolation")
    return reward - dot(w0, w0)


def prefix_rows(data, dimension):
    rows = []
    for row in data:
        if len(row["gradient"]) != dimension:
            raise ValueError("Gradient dimension differs from the initial point")
        rows.append(([scalar(a) for a in row["gradient"]], scalar(row["value"])))
    return rows


def prefix_control():
    # The nonsilver first step of length eight produces a positive prefix excess.
    margin = prefix_margin([Q2(8)], ONE, [ONE], [([ZERO], ZERO)], [([ONE/2], ONE/8)])
    # R=1 and s=32 in the escape construction; check the entire realized trace.
    b = ONE/24
    gplanes = [[ZERO, ZERO], [b, ZERO], [b-ONE/8, ONE/2]]
    w = [ONE, ONE]
    for i, hi in enumerate([Q2(8)] + [ONE]*23 + [ZERO]):
        q = gplanes[2 if i == 0 else 1]
        y = sub(w, q)
        gv = dot(q, y)
        if any((dot(u, y)-gv).positive() for u in gplanes):
            raise ArithmeticError("The predicted supporting plane is inactive")
        w = sub(w, scaled(q, hi))
    original_gap = gv - Q2(2)/(4*Q2(32))
    if margin != ONE or original_gap != Q2(7)/576:
        raise ArithmeticError("Escape-ray control changed")
    print("Nonsilver prefix excess and realized objective excess:",
          margin.triple(), original_gap.triple())


def self_test():
    # A known one-query violation at L=2, outside the conjectured interval.
    # The first function is z_1^2 and the second is the diagonal line indicator.
    L = Q2(2)
    w = [Q2(-1), Q2(3)]
    f = [([Q2(-2)/3, ZERO], ZERO, ONE/9), ([Q2(10)/3, ZERO], ZERO, Q2(25)/9)]
    g = [([Q2(-4)/3, Q2(4)/3], ZERO, ZERO)]
    _, _, old = samples([], w, f, g, ZERO)
    if old != Q2(5)/18:
        raise ArithmeticError("Control gap changed")
    eps, _, gap, _, _ = lift([], L, w, f, g)
    # Check also a multistep trace. Step 8 is outside the silver schedules.
    w = [ONE]
    f = [([ZERO], ZERO, ZERO)]*3
    g = [([ONE/2], ZERO, ONE/8), ([-Q2(3)/2], ZERO, Q2(9)/8)]
    eps2, _, gap2, _, _ = lift([Q2(8)], ONE, w, f, g)
    print("Exact out-of-scope controls (epsilon, lifted excess):",
          eps.triple(), gap.triple(), "and", eps2.triple(), gap2.triple())


def main():
    parser = ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("witness", type=Path, nargs="?")
    group.add_argument("--self-test", action="store_true")
    group.add_argument("--prefix", type=Path)
    args = parser.parse_args()
    if args.self_test:
        self_test()
        prefix_control()
        return
    data = json.loads((args.prefix or args.witness).read_text())
    L = scalar(data["L"])
    if not L.positive() or not (Q2(-1, 2)-L).positive():
        raise ValueError("Choose 0 < L < 2*sqrt(2)-1 for Conjecture 5.6")
    w = [scalar(a) for a in data["w0"]]
    if args.prefix is not None:
        n = len(data["g"])
        if n < 1 or len(data["f"]) != n:
            raise ValueError("Supply one first and one second sample per prefix update")
        h = silver_steps(n.bit_length())[:n]
        margin = prefix_margin(h, L, w, prefix_rows(data["f"], len(w)),
                               prefix_rows(data["g"], len(w)))
        if not margin.positive():
            raise ValueError("The prefix escape criterion has no strict excess")
        print("Verified a strict prefix violation of (20) in the conjectured range.")
        print("Prefix length =", n, "signed excess =", margin.triple())
        return
    k = data["k"]
    if type(k) is not int or k < 1:
        raise ValueError("Choose an integer k >= 1 for Conjecture 5.6")
    h = silver_steps(k)
    f = parse_rows(data["f"], len(h)+2, len(w))
    g = parse_rows(data["g"], len(h)+1, len(w))
    eps, delta, gap, _, _ = lift(h, L, w, f, g)
    print(f"Verified Conjecture 5.6 counterexample at N={len(h)+1} and L={L.triple()}.")
    print("epsilon =", eps.triple(), "delta =", delta.triple(), "signed excess =", gap.triple())


if __name__ == "__main__":
    main()

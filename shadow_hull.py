"""Certify a silver DRS counterexample with cumulative slopes and a separating vector.

JSON keys are k, L, p, q, u, m and t. The two slope lists have 2**k vector
entries; u is the comparison displacement, m the first gradient there, and
t the terminal separating vector. Scalars are integers or [a,b,d] for
(a+b*sqrt(2))/d. The CLI always regenerates the original silver schedule.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
import json
from pathlib import Path

from exact import ONE, ZERO, Q2, dot, silver_steps
from tangent_witness import magnitude, scalar, scaled, sub


def add(left, right):
    return [a+b for a, b in zip(left, right, strict=True)]


def check_supports(points, slopes, name):
    for i, slope in enumerate(slopes):
        for j, point in enumerate(points):
            if dot(slope, sub(points[i], point)).positive():
                raise ValueError(f"Invalid {name} support from index {i} to {j}")


@dataclass(frozen=True)
class Result:
    excess_lower_bound: Q2
    height_slope: Q2
    lift_radius_squared: Q2


def check(steps, smoothness, ps, qs, u, m, t):
    if not smoothness.positive() or not (Q2(-1, 2)-smoothness).positive():
        raise ValueError("L must lie strictly inside the conjectured interval")
    if not u or len(ps) != len(steps)+1 or len(qs) != len(ps):
        raise ValueError("Expected one pair of slopes at every query")
    if any(len(v) != len(u) for v in [m, t, *ps, *qs]):
        raise ValueError("Every vector must have the dimension of u")
    s = ONE + sum(steps, ZERO)
    kappa = ONE + ONE/smoothness
    partial = scaled(u, ZERO)
    first, second = [], []
    for i, (p, q) in enumerate(zip(ps, qs, strict=True)):
        first.append(add(partial, scaled(p, kappa)))
        d = add(p, q)
        second.append(add(add(partial, p), d))
        if i < len(steps):
            partial = add(partial, scaled(d, steps[i]))
    first.append(add(u, scaled(m, kappa)))
    anchor = add(u, m)
    check_supports(first, [*ps, m], "first")
    check_supports([*second, anchor], qs, "second")

    values = [dot(t, sub(second[-1], z)) for z in first]
    least = values[0]
    for value in values[1:]:
        if (least-value).positive():
            least = value
    terminal = smoothness * (2*least-dot(t, t))
    excess = 2*s*(terminal-dot(m, m)/smoothness)-dot(u, u)

    # Center at the comparison point a. The second term there is the
    # indicator of the translated hull plus the affine functional m.
    tilts = [dot(m, sub(anchor, z)) for z in second]
    slope = ONE + sum((magnitude(v) for v in tilts), ZERO)/s
    if any(not (s*slope*slope+v).positive() for v in tilts):
        raise ArithmeticError("The extra coordinate did not expose every lifted shadow")
    return Result(excess, slope, dot(u, u)+(2*s*slope)*(2*s*slope))


def self_test():
    # f(x)=x^2/4, g=0 in physical coordinates, w=1, comparator a=1/2.
    L, u, m = ONE/2, [ONE/4], [ONE/4]
    def run(h):
        w = ONE-h/3
        t = [-w/3]
        result = check([h], L, [[ONE/3], [w/3]], [[ZERO], [ZERO]], u, m, t)
        actual = 4*(ONE+h)*(w*w/36-ONE/16)-ONE/16
        if result.excess_lower_bound != actual:
            raise AssertionError("Separating-hyperplane bound disagrees with the actual objective")
        return result
    hit = run(Q2(12))
    if hit.excess_lower_bound != Q2(155)/16 or run(silver_steps(1)[0]).excess_lower_bound.positive():
        raise AssertionError("Incorrect sign on a positive or negative control")
    try:
        check([Q2(12)], L, [[ONE/3], [Q2(-2)]], [[ZERO], [ZERO]], u, m, [ONE])
    except ValueError as error:
        if "Invalid first support" not in str(error):
            raise
    else:
        raise AssertionError("Inconsistent support accepted")
    print("The silver control, arbitrary comparator and invalid-hull rejection passed.")
    print("Relaxation 12 gives exact scaled excess 155/16, including the comparison lift.")


def main():
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--witness", type=Path)
    mode.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    data = json.loads(args.witness.read_text())
    k = data["k"]
    if type(k) is not int or k < 1:
        raise ValueError("The original schedule needs a positive integer k")
    def vec(xs):
        return [scalar(x) for x in xs]
    result = check(silver_steps(k), scalar(data["L"]), [vec(v) for v in data["p"]],
                   [vec(v) for v in data["q"]], vec(data["u"]), vec(data["m"]), vec(data["t"]))
    if result.excess_lower_bound.positive():
        print("Strict original-interval violation certified with a minimizer at zero.")
        print("Scaled excess lower bound =", result.excess_lower_bound.triple())
        print("Lift slope =", result.height_slope.triple())
        print("Squared initial radius =", result.lift_radius_squared.triple())
    else:
        print("Supports verified. The supplied separator gives no strict violation.")


if __name__ == "__main__":
    main()

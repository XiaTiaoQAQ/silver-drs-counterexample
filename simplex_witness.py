"""Exact vertex checks for the two-simplex formulation of Conjecture 5.6.

A JSON witness gives k, L, w0, C and D. Each list starts with its nearest-pair
vertex and then has a vertex per query. C has one further vertex for the
projection of the last second shadow. Scalars are integers or [a,b,d] for
(a+b sqrt(2))/d. The CLI accepts only the conjectured open smoothness interval.
"""
import argparse
import json
from pathlib import Path

from exact import ONE, ZERO, RHO, Q2, dot, silver_steps
from tangent_witness import scalar, scaled, sub


def add(u, v):
    return [x + y for x, y in zip(u, v, strict=True)]


def replay(steps, smoothness, w0, first, second):
    n = len(steps) + 1
    if (not w0 or len(first) != n + 2 or len(second) != n + 1
            or any(len(z) != len(w0) for z in first + second)):
        raise ValueError("Inconsistent vertex counts or dimensions")
    if not smoothness.positive() or any(not h.positive() for h in steps):
        raise ValueError("Positive smoothness and steps are required")

    count = 0
    least = None

    def project(vertices, index, point, name):
        nonlocal count, least
        selected = vertices[index]
        normal = sub(point, selected)
        for j, other in enumerate(vertices):
            if j == index:
                continue
            gap = dot(normal, sub(selected, other))
            if not gap.positive():
                raise ValueError(f"{name} support at vertex {index} against vertex {j}")
            if least is None or (least - gap).positive():
                least = gap
            count += 1
        return selected

    cstar, bstar = first[0], second[0]
    project(first, 0, bstar, "nearest pair C")
    project(second, 0, cstar, "nearest pair D")
    normal = sub(bstar, cstar)
    wstar = add(bstar, scaled(normal, smoothness))
    w = w0
    for i in range(n):
        a = project(first, i + 1, w, "first projection")
        x = scaled(add(w, scaled(a, smoothness)), ONE / (ONE + smoothness))
        y = project(second, i + 1, sub(scaled(x, 2), w), "second projection")
        if i < len(steps):
            w = add(w, scaled(sub(y, x), steps[i]))
    cy = project(first, n + 1, y, "terminal objective")
    sep = sub(y, cy)
    radius = sub(w0, wstar)
    s = ONE + sum(steps, ZERO)
    excess = 2*s*smoothness*(dot(sep, sep) - dot(normal, normal)) - dot(radius, radius)
    return excess, count, least


def separating_example(steps, smoothness):
    """Construct the two auxiliary parabolic arcs in Theorem 6 over Q(sqrt(2))."""
    radius = ONE
    while True:
        m = ONE / radius
        a = ONE / (ONE + (ONE + smoothness)*m)
        first_slope = (ONE + m)*a
        reflected = 2*first_slope - ONE
        second_slope = reflected / (ONE + smoothness*m)
        residual = first_slope - second_slope
        if reflected.positive() and all((ONE-h*residual).positive() for h in steps):
            break
        radius *= 2
    phase = [ONE]
    for h in steps:
        phase.append(phase[-1]*(ONE - h*residual))
    first_coords = [ZERO, *(a*z for z in phase), second_slope*phase[-1]/(ONE+m)]
    second_coords = [ZERO, *(second_slope*z for z in phase)]
    eps = ONE
    while True:
        def arc(z, upper):
            u = eps*z
            height = u*u/(2*radius)
            return [u, height if upper else -ONE-height]
        first = [arc(z, True) for z in first_coords]
        second = [arc(z, False) for z in second_coords]
        w = [eps, -ONE-smoothness]
        try:
            replay(steps, smoothness, w, first, second)
            return w, first, second
        except ValueError:
            eps = eps / 2


def self_test():
    for k in (1, 2):
        steps, smoothness = silver_steps(k), Q2(9, 0, 5)
        w, first, second = separating_example(steps, smoothness)
        excess, count, _ = replay(steps, smoothness, w, first, second)
        if excess.positive() or count != 2*(2**k+1)**2:
            raise AssertionError("Silver control")
        print(f"Silver N={2**k}, L=9/5: {count} strict supports, nonpositive excess")
        wrong = first[:]
        wrong[1], wrong[-1] = wrong[-1], wrong[1]
        try:
            replay(steps, smoothness, w, wrong, second)
        except ValueError:
            pass
        else:
            raise AssertionError("Swapped projection labels were accepted")

    # Horizontal C={0}, unrestricted horizontal D and relaxation 12.
    # A small independent example breaks all projection ties while preserving the sign.
    steps, smoothness = [Q2(12)], ONE/2
    w, first, second = separating_example(steps, smoothness)
    weight = ONE/100
    w = [ONE] + scaled(w, weight)
    first = [[ZERO] + scaled(row, weight) for row in first]
    second = [[v] + scaled(row, weight) for v, row in zip([ZERO, ONE/3, -ONE], second, strict=True)]
    excess, count, _ = replay(steps, smoothness, w, first, second)
    if not excess.positive() or count != 18:
        raise AssertionError("Nonsilver positive control")
    print("Nonsilver h=12, L=1/2: 18 strict supports, positive excess")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", nargs="?", type=Path)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        self_test()
    if args.witness:
        data = json.loads(args.witness.read_text())
        k, smoothness = data["k"], scalar(data["L"])
        if type(k) is not int or k < 1 or not smoothness.positive() or not (2*RHO-3-smoothness).positive():
            raise ValueError("Expected k >= 1 and 0 < L < 2 sqrt(2)-1")
        def vector(row):
            return [scalar(entry) for entry in row]
        excess, count, least = replay(silver_steps(k), smoothness, vector(data["w0"]),
                                      [vector(v) for v in data["C"]], [vector(v) for v in data["D"]])
        print(f"{count} strict supports, minimum {least.triple()}, scaled excess {excess.triple()}")
        if not excess.positive():
            raise SystemExit("This input satisfies the objective bound.")
        print("Verified strict counterexample to Conjecture 5.6.")
    elif not args.self_test:
        parser.error("provide a witness or --self-test")


if __name__ == "__main__":
    main()

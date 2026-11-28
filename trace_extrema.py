"""Certify a centered DRS trace using gradients alone, in Q(sqrt(2)).

JSON fields are L, w0, f, g and either k (terminal mode) or mode="prefix".
f and g are arrays of gradient vectors, one per query. Terminal mode also
takes a vector test_slope for the lower bound in (22). Scalars are integers
or [a,b,d] representing (a+b*sqrt(2))/d. The procedure prints a signed
excess, and explicitly identifies a counterexample only if it is positive.
"""
from argparse import ArgumentParser
import json
from pathlib import Path

from exact import ONE, ZERO, Q2, dot, silver_steps
from tangent_witness import interpolates, prefix_margin, scalar, scaled, sub


def larger(a, b):
    return a if (a - b).positive() else b


def maximal_paths(edges):
    """Maximum path lengths from vertex 0. All edge rows are sources."""
    values = edges[0].copy()
    n = len(edges)
    if n == 1:
        return values
    for _ in range(n - 1):
        updated = values.copy()
        for j, row in enumerate(edges):
            for i, weight in enumerate(row):
                updated[i] = larger(updated[i], values[j] + weight)
        if updated == values:
            return values
        values = updated
    # Initial values already took one edge. An improving walk of length n
    # must have a positive cycle since the graph has n vertices.
    raise ValueError("Gradient samples have a positive interpolation cycle")


def extrema(points, gradients, L=None):
    """Simultaneous minimum and maximum interpolable values, anchored at zero."""
    coef = ONE/(2*L) if L is not None else ZERO
    edges = []
    for x, p in zip(points, gradients, strict=True):
        row = []
        for y, q in zip(points, gradients, strict=True):
            delta = sub(q, p)
            row.append(dot(p, sub(y, x)) + coef*dot(delta, delta))
        edges.append(row)
    low = maximal_paths(edges)
    high = [-v for v in maximal_paths([list(row) for row in zip(*edges, strict=True)])]
    for v in (low, high):
        if v[0] != ZERO or not interpolates(list(zip(points, gradients, v, strict=True)), L):
            raise ArithmeticError("Path values failed independent interpolation checks")
    return low, high


def trace(w0, h, p, q):
    w = w0
    xs, ys = [scaled(w0, ZERO)], [scaled(w0, ZERO)]
    for i, (a, b) in enumerate(zip(p, q, strict=True)):
        x = sub(w, a)
        y = sub(sub(x, a), b)
        xs.append(x)
        ys.append(y)
        if i < len(h):
            w = sub(w, scaled(sub(x, y), h[i]))
    return xs, ys


def terminal_margin(w0, h, L, p, q, test_slope):
    """A lower bound for the pointwise greatest possible last objective."""
    if len(p) != len(h) + 1 or len(q) != len(p):
        raise ValueError("A terminal trace needs one query after the updates")
    xs, ys = trace(w0, h, p, q)
    zero = scaled(w0, ZERO)
    grads = [zero] + p
    _, f = extrema(xs, grads, L)
    _, g = extrema(ys, [zero] + q)
    lower = None
    for x, a, v in zip(xs, grads, f, strict=True):
        delta = sub(a, test_slope)
        at = v + dot(test_slope, sub(ys[-1], x)) - dot(delta, delta)/(2*L)
        if lower is None or (lower-at).positive():
            lower = at
    return lower + g[-1] - dot(w0, w0)/(4*(ONE+sum(h, ZERO)))


def best_prefix(w0, h, L, p, q):
    if len(p) != len(h) or len(q) != len(h) or not h:
        raise ValueError("A prefix needs one pair of gradients for each update")
    xs, ys = trace(w0, h, p, q)
    zero = scaled(w0, ZERO)
    f, _ = extrema(xs, [zero] + p, L)
    g, _ = extrema(ys, [zero] + q)
    return prefix_margin(h, L, w0, list(zip(p, f[1:], strict=True)),
                         list(zip(q, g[1:], strict=True)))


def control():
    # Curvature one sampled at 0, 1, 3 with smoothness cap two.
    z = [[ZERO], [ONE], [Q2(3)]]
    lo, hi = extrema(z, z, Q2(2))
    if lo != [ZERO, ONE/4, Q2(13)/4] or hi != [ZERO, Q2(3)/4, Q2(23)/4]:
        raise ArithmeticError("Three-point distance calculation changed")
    try:
        extrema([[ZERO], [ONE]], [[ZERO], [-ONE]], ONE)
    except ValueError:
        pass
    else:
        raise ArithmeticError("An inconsistent gradient pair passed")
    # The original conjecture admits this equality instance at every tested level.
    for k in (1, 2, 3):
        h = silver_steps(k)
        s = ONE + sum(h, ZERO)
        n = len(h)+1
        margin = terminal_margin([ONE], h, ONE, [[ZERO]]*n, [[ONE/(2*s)]]*n, [ZERO])
        if margin != ZERO:
            raise ArithmeticError("The sharp affine control lost equality")
    # The one-query counter at L=2 and length-eight prefix are outside the target.
    one_query = terminal_margin([-ONE, Q2(3)], [], Q2(2), [[-Q2(2)/3, ZERO]],
                                [[-Q2(4)/3, Q2(4)/3]], [Q2(10)/3, ZERO])
    prefix = best_prefix([ONE], [Q2(8)], ONE, [[ZERO]], [[ONE/2]])
    if one_query != Q2(5)/18 or prefix != Q2(3):
        raise ArithmeticError("Out-of-scope positive controls changed")
    print("Path extrema, cycle rejection and three sharp silver controls passed.")
    print("Out-of-scope terminal and optimized prefix excesses:",
          one_query.triple(), prefix.triple())


def main():
    parser = ArgumentParser(description=__doc__)
    arg = parser.add_mutually_exclusive_group(required=True)
    arg.add_argument("witness", type=Path, nargs="?")
    arg.add_argument("--self-test", action="store_true")
    opts = parser.parse_args()
    if opts.self_test:
        control()
        return
    data = json.loads(opts.witness.read_text())
    L = scalar(data["L"])
    if not L.positive() or not (Q2(-1, 2)-L).positive():
        raise ValueError("Choose 0 < L < 2*sqrt(2)-1")
    w0 = [scalar(a) for a in data["w0"]]

    def vector(entries):
        if len(entries) != len(w0):
            raise ValueError("Inconsistent vector dimensions")
        return [scalar(a) for a in entries]

    p = [vector(row) for row in data["f"]]
    q = [vector(row) for row in data["g"]]
    mode = data.get("mode", "terminal")
    if mode == "prefix":
        h = silver_steps(len(p).bit_length())[:len(p)]
        v = best_prefix(w0, h, L, p, q)
        print("Largest prefix excess for these gradients:", v.triple())
    elif mode == "terminal":
        k = data["k"]
        if type(k) is not int or k < 1 or len(p) != 2**k:
            raise ValueError("Specify k >= 1 and exactly 2^k query pairs")
        v = terminal_margin(w0, silver_steps(k), L, p, q, vector(data["test_slope"]))
        print("Certified lower bound for the terminal excess:", v.triple())
    else:
        raise ValueError("Unknown trace mode")
    if v.positive():
        print("Strict Conjecture 5.6 counterexample certified by the trace construction.")


if __name__ == "__main__":
    main()

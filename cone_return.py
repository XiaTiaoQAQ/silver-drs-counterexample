"""Exact two-generator block interpolation and dyadic return tests.

A JSON witness contains k, L, starts, p, q, tip, A, B. The two rows of
starts and tip are spatial vectors. Each time slice in p or q has the
same shape. A and B are 2-by-2 matrices acting on column coefficients.
An integer or [a,b,d] represents (a+b*sqrt(2))/d.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import combinations
import json
from pathlib import Path

from exact import ONE, RHO, ZERO, Q2, dot, silver_steps
from tangent_witness import scalar, scaled, sub
from trace_extrema import trace


IDENTITY = [[ONE, ZERO], [ZERO, ONE]]


def transpose(matrix):
    return [list(row) for row in zip(*matrix, strict=True)]


def matmul(left, right):
    columns = transpose(right)
    return [[dot(row, col) for col in columns] for row in left]


def linear_combination(left, right, factor):
    return [[a + factor*b for a, b in zip(x, y, strict=True)]
            for x, y in zip(left, right, strict=True)]


def solve_unique(matrix, rhs):
    rows = [[*row, value] for row, value in zip(matrix, rhs, strict=True)]
    for col in range(len(rows)):
        pivot = next((i for i in range(col, len(rows)) if rows[i][col] != ZERO), None)
        if pivot is None:
            return None
        rows[col], rows[pivot] = rows[pivot], rows[col]
        denom = rows[col][col]
        rows[col] = [v/denom for v in rows[col]]
        for i, row in enumerate(rows):
            if i != col and row[col] != ZERO:
                rows[i] = sub(row, scaled(rows[col], row[col]))
    return [row[-1] for row in rows]


def simplex_minimum(matrix):
    """Minimum of a symmetric quadratic form on the standard simplex."""
    n = len(matrix)
    best = None
    for size in range(1, n+1):
        for ids in combinations(range(n), size):
            system = [[matrix[i][j] for j in ids] + [-ONE] for i in ids]
            system.append([ONE]*size + [ZERO])
            sol = solve_unique(system, [ZERO]*size + [ONE])
            if sol is None or any((-v).positive() for v in sol[:-1]):
                continue
            value = sol[-1]
            if best is None or (best[0]-value).positive():
                x = [ZERO]*n
                for i, weight in zip(ids, sol[:-1], strict=True):
                    x[i] = weight
                best = value, x
    if best is None:
        raise ArithmeticError("The vertices of the simplex must be feasible")
    return best


def cross(gradients, points):
    return [[dot(u, z) for z in points] for u in gradients]


def check_interpolation(points, gradients):
    diagonal = [cross(g, z) for g, z in zip(gradients, points, strict=True)]
    for i, matrix in enumerate(diagonal):
        if matrix != transpose(matrix):
            raise ValueError(f"The gradients on cone {i} give an asymmetric quadratic form")
    for i, slopes in enumerate(gradients):
        for j, z in enumerate(points):
            if i == j:
                matrix = diagonal[i]
                a, b = matrix[0]
                c = matrix[1][1]
                if any((-x).positive() for x in (a, c, a*c-b*b)):
                    raise ValueError(f"Negative curvature on cone {i}")
                continue
            neg = [scaled(row, -ONE) for row in cross(slopes, z)]
            block = [[*a, *b] for a, b in zip(diagonal[i], neg, strict=True)]
            block.extend([*a, *b] for a, b in zip(transpose(neg), diagonal[j], strict=True))
            if (-simplex_minimum(block)[0]).positive():
                raise ValueError(f"Incompatible supports from cone {i} to cone {j}")


def vector(matrix, x):
    return [dot(row, x) for row in matrix]


def quadratic(matrix, x):
    return dot(x, vector(matrix, x))


def upper_orthant_minimum(matrix, z):
    """For a nonnegative homogeneous quadratic in two variables, minimize over x >= z."""
    values = [quadratic(matrix, z)]
    for i, j in ((0, 1), (1, 0)):
        if matrix[j][j].positive():
            t = -matrix[i][j]*z[i]/matrix[j][j]
            if (t-z[j]).positive():
                x = list(z)
                x[j] = t
                values.append(quadratic(matrix, x))
    best = values[0]
    for value in values[1:]:
        if (best-value).positive():
            best = value
    return best


def subinvariant_directions(matrix):
    """Endpoints and midpoint of feasible v=(t,1-t) satisfying matrix*v >= v."""
    low, high = ZERO, ONE
    for i, row in enumerate(matrix):
        a, b = sub(row, IDENTITY[i])
        slope = a-b
        if slope == ZERO:
            if (-b).positive():
                return []
        else:
            cut = -b/slope
            if slope.positive() and (cut-low).positive():
                low = cut
            if (-slope).positive() and (high-cut).positive():
                high = cut
    if (low-high).positive():
        return []
    return [[t, ONE-t] for t in (low, (low+high)/2, high)]


@dataclass(frozen=True)
class ConeBlock:
    mass: Q2
    initial: list
    terminal: list
    first_seam: list
    residual: list

    def crossing(self, lookahead):
        if lookahead < 0:
            raise ValueError("Lookahead must be nonnegative")
        product = IDENTITY
        power = ONE
        for j in range(lookahead+1):
            s = self.mass*power
            terminal = matmul(matmul(transpose(product), self.terminal), product)
            gap, start = simplex_minimum(linear_combination(self.initial, terminal, -2*s))
            if (-gap).positive():
                return j, start, -gap, "direct"
            seam = linear_combination(self.first_seam, self.residual, (power-ONE)/RHO)
            for start in subinvariant_directions(matmul(seam, product)):
                minimum = upper_orthant_minimum(self.terminal, vector(product, start))
                if minimum.positive():
                    radius = quadratic(self.initial, start)
                    lower = 2*s*minimum
                    level = j
                    while not (lower-radius).positive():
                        lower *= RHO
                        level += 1
                    return level, start, lower-radius, "persistent lower bound"
            if j < lookahead:
                product = matmul(matmul(product, seam), product)
                power *= RHO
        return None


def check_block(steps, smoothness, starts, ps, qs, tips, first_seam, residual):
    if not smoothness.positive() or not (Q2(-1, 2)-smoothness).positive():
        raise ValueError("Smoothness must lie in the open conjectured interval")
    n = len(steps)+1
    if len(starts) != 2 or not starts[0] or len(ps) != n or len(qs) != n:
        raise ValueError("The test needs two generators and one slope pair at each query")
    dim = len(starts[0])
    for sample in [starts, *ps, *qs, tips]:
        if len(sample) != 2 or any(len(v) != dim for v in sample):
            raise ValueError("The two vectors in every sample must match the ambient dimension")
    for matrix in (first_seam, residual):
        if len(matrix) != 2 or any(len(row) != 2 or any((-x).positive() for x in row)
                                  for row in matrix):
            raise ValueError("Return matrices must be nonnegative and two by two")
    trajectories = [trace(start, steps, [row[i] for row in ps], [row[i] for row in qs])
                    for i, start in enumerate(starts)]
    xs = [[trajectory[0][j+1] for trajectory in trajectories] for j in range(n)]
    ys = [[trajectory[1][j+1] for trajectory in trajectories] for j in range(n)]
    end = linear_combination(xs[-1], ps[-1], ONE)
    d = linear_combination(ps[-1], qs[-1], ONE)
    s = ONE+sum(steps, ZERO)
    if linear_combination(end, d, -(ONE+s/RHO)) != matmul(transpose(first_seam), starts):
        raise ValueError("The first seam leaves the prescribed cone coordinates")
    if [scaled(row, -s) for row in d] != matmul(transpose(residual), starts):
        raise ValueError("The terminal residual disagrees with its coefficient matrix")
    z = [linear_combination(x, p, -ONE/smoothness) for x, p in zip(xs, ps, strict=True)]
    z.append(linear_combination(ys[-1], tips, -ONE/smoothness))
    check_interpolation(z, [*ps, tips])
    check_interpolation(ys, qs)
    raw = cross(linear_combination(tips, qs[-1], ONE), ys[-1])
    terminal = [scaled(row, ONE/2) for row in linear_combination(raw, transpose(raw), ONE)]
    return ConeBlock(s, cross(starts, starts), terminal, first_seam, residual)


def control():
    # A continuous two-piece quadratic Moreau envelope with distinct, noncommuting Hessians.
    def frac(n, d=100):
        return Q2(n, 0, d)
    hp = [[frac(90), frac(2)], [frac(2), frac(90)]]
    hm = [[frac(87), frac(2)], [frac(2), frac(90)]]
    z = [[ZERO, ZERO], [ZERO, ZERO]]
    def model(step):
        s = ONE+step
        end = linear_combination(IDENTITY, hp, -step)
        d = matmul(hm, end)
        a = linear_combination(end, d, -(ONE+s/RHO))
        b = [scaled(row, -s) for row in d]
        return check_block([step], ONE, IDENTITY, [z, z], [transpose(hp), transpose(d)],
                           z, a, b)
    def iterate(steps, start):
        w = start
        for step in steps:
            w = sub(w, scaled(vector(hm if (-w[0]).positive() else hp, w), step))
        d = vector(hm if (-w[0]).positive() else hp, w)
        return dot(d, sub(w, d))/2
    changed = model(Q2(2))
    if matmul(changed.first_seam, changed.residual) == matmul(changed.residual, changed.first_seam):
        raise AssertionError("Control return matrices should not commute")
    hit = changed.crossing(4)
    if hit is None:
        raise AssertionError("The changed schedule must cross")
    level, start, certified, method = hit
    steps = [Q2(2)]
    for _ in range(level):
        steps = [*steps, ONE+(ONE+sum(steps, ZERO))/RHO, *steps]
    actual = 4*(ONE+sum(steps, ZERO))*iterate(steps, start)-dot(start, start)
    if not actual.positive() or (certified-actual).positive():
        raise AssertionError("Independent iteration failed to reproduce the crossing")
    silver = model(silver_steps(1)[0])
    if silver.crossing(4) is not None:
        raise AssertionError("The silver control must satisfy the bound")
    if simplex_minimum([[ONE, -Q2(2)], [-Q2(2), ONE]])[0] != -ONE/2:
        raise AssertionError("A negative interior minimum was missed")
    if simplex_minimum([[ONE, ONE], [ONE, ONE]])[0] != ONE:
        raise AssertionError("A singular face was mishandled")
    e = [[ONE if i == j else ZERO for j in range(4)] for i in range(4)]
    b = frac(70)
    second = [[b, b, ONE, ZERO], [b, b, ZERO, ONE]]
    try:
        check_interpolation([e[:2], second], [e[:2], e[2:]])
    except ValueError as error:
        if str(error) != "Incompatible supports from cone 0 to cone 1":
            raise
    else:
        raise AssertionError("Compatible generator rays hid an incompatible interior mixture")
    print("Two-generator interpolation, interior mixture rejection, noncommuting returns and the silver control passed.")
    print(f"Changing the first step to 2 certifies a crossing at {2**(level+1)} queries ({method}).")


def main():
    parser = ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--self-test", action="store_true")
    group.add_argument("--witness", type=Path)
    parser.add_argument("--lookahead", type=int, default=4)
    args = parser.parse_args()
    if args.self_test:
        control()
        return
    data = json.loads(args.witness.read_text())
    k = data["k"]
    if type(k) is not int or k < 1:
        raise ValueError("k must be a positive integer")
    def vectors(rows):
        return [[scalar(x) for x in row] for row in rows]
    block = check_block(silver_steps(k), scalar(data["L"]), vectors(data["starts"]),
                        [vectors(z) for z in data["p"]], [vectors(z) for z in data["q"]],
                        vectors(data["tip"]), vectors(data["A"]), vectors(data["B"]))
    hit = block.crossing(args.lookahead)
    if hit is None:
        print("The block interpolates. No strict violation was certified within the lookahead.")
    else:
        j, start, lower, method = hit
        print(f"Strict original-interval violation at 2^({k}+{j}) queries ({method}).")
        for label, values in [("Initial coefficients", start), ("Scaled excess lower bound", [lower])]:
            triples = [v.triple() for v in values]
            if all(abs(c).bit_length() <= 12000 for entry in triples for c in entry):
                print(label, "=", triples)
            else:
                print(label, "coefficient bit lengths =", [[abs(c).bit_length() for c in entry]
                                                          for entry in triples])


if __name__ == "__main__":
    main()

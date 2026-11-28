"""Find interior dual multipliers numerically, then restore exact equalities in Q(sqrt(2))."""
import argparse
import json
from math import sqrt

import cvxpy as cp
import numpy as np
from scipy import linalg, sparse

from exact import ONE, ZERO, Q2
from verify import HERE, SMOOTHNESS_CAPS, Model


def real(q):
    return (q.a + sqrt(2) * q.b) / q.d


def solve_field(matrix, rhs):
    """Gaussian elimination in the exact field on the small independent constraint block."""
    n = len(rhs)
    a = [row[:] + [b] for row, b in zip(matrix, rhs, strict=True)]
    for j in range(n):
        pivot = next(i for i in range(j, n) if a[i][j] != ZERO)
        a[j], a[pivot] = a[pivot], a[j]
        for i in range(j + 1, n):
            if a[i][j] == ZERO:
                continue
            ratio = a[i][j] / a[j][j]
            for t in range(j + 1, n + 1):
                a[i][t] -= ratio * a[j][t]
            a[i][j] = ZERO
    x = [ZERO] * n
    for i in reversed(range(n)):
        x[i] = (a[i][-1] - sum((a[i][j] * x[j] for j in range(i + 1, n)), ZERO)) / a[i][i]
    return x


def make(k):
    if k not in SMOOTHNESS_CAPS:
        raise ValueError(f"the recorded levels are {sorted(SMOOTHNESS_CAPS)}")
    smoothness = SMOOTHNESS_CAPS[k]
    model = Model(k, smoothness)
    if k >= 7:
        from position_search import search
        rounded, rank = search(model, smoothness, real, solve_field)
    else:
        rounded, rank = dense_search(model, k)
    out = HERE / "certificates" / f"level-{k}.json"
    data = {"level": k, "gamma_L_max": smoothness.triple() if k >= 6 else 2,
            "multipliers": [w.triple() for w in rounded]}
    out.write_text(json.dumps(data, separators=(",", ":")) + "\n")
    print(f"N={model.n}, verified PSD rank {rank}, wrote {out.name}", flush=True)


def dense_search(model, k):
    n, m = model.n, model.m
    value_count = 2 * n + 1
    columns = []
    block_rows, block_columns, block_values = [], [], []
    for edge_index, edge in enumerate(model.edges):
        col = [ZERO] * (value_count + m)
        _, left, right = edge
        if left.value >= 0:
            col[left.value] += ONE
        if right.value >= 0:
            col[right.value] -= ONE
        for i, j, coeff in model.terms(edge):
            if model.witness[j] != ZERO:
                col[value_count + i] += 2 * coeff * model.witness[j]
            if i and j:
                block_rows.append((i - 1) * (m - 1) + j - 1)
                block_columns.append(edge_index)
                block_values.append(real(coeff))
        columns.append(col)
    rhs = [ZERO] * (value_count + m)
    rhs[n] = rhs[value_count - 1] = rhs[value_count] = -ONE
    A = np.array([[real(x) for x in col] for col in columns]).T
    _, r, order = linalg.qr(A.T, mode="economic", pivoting=True)
    rows = order[:np.count_nonzero(abs(np.diag(r)) > 1e-8)]
    a = A[rows, :]
    weights = cp.Variable(len(columns))
    margin = cp.Variable()
    blocks = sparse.csc_matrix((block_values, (block_rows, block_columns)),
                               shape=((m - 1) ** 2, len(columns)))
    slack = cp.reshape(blocks @ weights, (m - 1, m - 1), order="C")
    problem = cp.Problem(cp.Maximize(margin), [
        a @ weights == np.array([real(rhs[i]) for i in rows]),
        weights >= margin, weights <= (50 if k == 6 else 20), slack >> margin * np.eye(m - 1),
    ])
    problem.solve(solver="CLARABEL", max_threads=6, tol_gap_abs=1e-9,
                  tol_gap_rel=1e-9, tol_feas=1e-9)
    if weights.value is None or margin.value <= 0:
        raise ValueError("solver did not locate an interior point")
    denominator = {1: 13, 6: 10**9}.get(k, 10**8)
    rounded = [Q2(round(float(x) * denominator), 0, denominator) for x in weights.value]
    pivots = linalg.qr(a, mode="economic", pivoting=True)[2][:len(rows)]
    restricted = [[columns[j][i] for j in pivots] for i in rows]
    residual = [rhs[i] - sum((col[i] * w for col, w in zip(columns, rounded, strict=True)
                              if col[i] != ZERO), ZERO) for i in rows]
    correction = solve_field(restricted, residual)
    for j, delta in zip(pivots, correction, strict=True):
        rounded[j] += delta
    return rounded, model.check(rounded)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("levels", nargs="+", type=int)
    for level in parser.parse_args().levels:
        make(level)

"""Find long-horizon multiplier certificates using consecutive states as Gram coordinates."""

from itertools import accumulate

import cvxpy as cp
import numpy as np
from scipy import linalg, sparse

from exact import ONE, ZERO, Q2, positive_dyadic_block, silver_steps


def selection(n, width):
    """Connect each dyadic subinterval to its two ends and its middle."""
    pairs = set()

    def visit(lo, hi):
        if hi - lo < 2:
            return
        mid = (lo + hi) // 2
        boundaries = {
            i for edge in (lo, mid, hi) for i in range(max(lo, edge - width), min(hi, edge + width))
        }
        for i in range(lo, hi):
            for j in boundaries:
                pairs.update(((i, j), (j, i)))
        visit(lo, mid)
        visit(mid, hi)

    visit(0, n)
    return pairs


def combine(x, y, factor=-1.0):
    result = x.copy()
    for j, v in y.items():
        result[j] = result.get(j, 0.0) + factor * v
    return {j: v for j, v in result.items() if v}


def search(model, smoothness, real, solve_field, width=1):
    n, m = model.n, model.m
    h = silver_steps(n.bit_length() - 1)
    prefixes = list(accumulate(h, initial=ZERO))
    mass = model.mass
    state = [2 - t / mass for t in prefixes]
    allowed = selection(n, width)
    origin = ({}, {})
    f_nodes, g_nodes = [origin], [origin]
    for i in range(n):
        w, p = {2 * i: 1.0}, {2 * i + 1: 1.0}
        if i < n - 1:
            inv = 1.0 / real(h[i])
            d = {2 * i: inv, 2 * i + 2: -inv}
        else:
            d = {2 * n: 1.0}
        x = combine(w, p)
        y = combine(x, d)
        f_nodes.append((x, p))
        g_nodes.append((y, combine(d, p)))
    f_nodes.append((y, {m - 1: 1.0}))

    # The first component of the Gram basis is w¹. Null-vector constraints
    # determine its row, so the search cone uses only the remaining coordinates.
    rows, cols, values = [], [], []
    constraints, rhs, edge_ids = [], [], []
    edge_number = 0
    for is_f, nodes in ((True, f_nodes), (False, g_nodes)):
        positions = [ZERO, *state, ONE] if is_f else [ZERO, *(t - ONE / mass for t in state)]
        sources = [*h, Q2(2), ZERO] if is_f else [*h, ONE]
        last = len(nodes) - 1
        # Divergence and axial moments are the function-value and null-vector
        # constraints on the sharp absolute-value example. One g divergence is redundant.
        flows = last if is_f else last - 1
        offset = len(rhs)
        rhs.extend(-ONE if j == last else ZERO for j in range(1, flows + 1))
        rhs.extend(-v / mass for v in sources)
        for i, (xi, pi) in enumerate(nodes):
            for j, (xj, pj) in enumerate(nodes):
                if i == j or (not is_f and j == 0):
                    continue
                original = edge_number
                edge_number += 1
                if 1 <= i <= n and 1 <= j <= n and (i - 1, j - 1) not in allowed:
                    continue
                eq = {}
                if 1 <= i <= flows:
                    eq[offset + i - 1] = ONE
                if 1 <= j <= flows:
                    eq[offset + j - 1] = -ONE
                if j:
                    eq[offset + flows + j - 1] = positions[i] - positions[j]
                edge = len(edge_ids)
                edge_ids.append(original)
                constraints.append(eq)

                def entry(a, b, v):
                    if a and b:
                        rows.append((a - 1) * (m - 1) + b - 1)
                        cols.append(edge)
                        values.append(v)

                for a, u in pj.items():
                    for b, v in combine(xi, xj).items():
                        entry(a, b, u * v / 2)
                        entry(b, a, u * v / 2)
                if is_f:
                    diff = combine(pi, pj)
                    for a, u in diff.items():
                        for b, v in diff.items():
                            entry(a, b, u * v / (2 * real(smoothness)))

    dim, size = len(rhs), len(constraints)
    if edge_number != len(model.edges):
        raise ArithmeticError("interpolation indexing mismatch")
    erows, ecols, evals = [], [], []
    for j, column in enumerate(constraints):
        for i, q in column.items():
            erows.append(i)
            ecols.append(j)
            evals.append(real(q))
    eq = sparse.csr_matrix((evals, (erows, ecols)), shape=(dim, size))
    scale = 1.0 / np.maximum(1e-4, abs(eq).max(axis=1).toarray().ravel())
    gram = sparse.csc_matrix((values, (rows, cols)), shape=((m - 1) ** 2, size))
    if n >= 256:
        # Even coordinates of the restricted matrix are smooth gradients.
        # Congruence by sqrt(gamma L) there balances the 1/(gamma L) terms.
        diagonal = np.ones(m - 1)
        diagonal[::2] = np.sqrt(real(smoothness))
        gram = sparse.diags(np.outer(diagonal, diagonal).ravel()) @ gram
    weights = cp.Variable(size)
    margin = cp.Variable()
    restricted = cp.reshape(gram @ weights, (m - 1, m - 1), order="C")
    program = cp.Problem(
        cp.Maximize(margin),
        [
            (sparse.diags(scale) @ eq) @ weights == scale * np.array([real(v) for v in rhs]),
            weights >= 1e-11,
            weights <= 20,
            1000 * restricted >> margin * np.eye(m - 1),
        ],
    )
    program.solve(
        solver="CLARABEL",
        max_threads=3,
        tol_gap_abs=2e-9,
        tol_feas=2e-10,
        tol_gap_rel=2e-9,
        max_iter=280,
    )
    if weights.value is None or margin.value <= 0:
        raise ArithmeticError("positive numerical margin not found")
    approx = weights.value
    denominator = 10**15
    rounded = [Q2(round(x * denominator), 0, denominator) for x in approx]
    residual = rhs.copy()
    for j, column in enumerate(constraints):
        for i, q in column.items():
            residual[i] -= q * rounded[j]
    # Prefer sizable multipliers when restoring the identities exactly.
    preference = np.maximum(1e-12, np.minimum(1.0, approx)) ** 0.4
    pivots = linalg.qr(eq.toarray() * preference, mode="economic", pivoting=True)[2][:dim]
    correction = solve_field(
        [[constraints[j].get(i, ZERO) for j in pivots] for i in range(dim)], residual
    )
    for j, q in zip(pivots, correction, strict=True):
        rounded[j] += q
    result = [ZERO] * len(model.edges)
    for j, q in zip(edge_ids, rounded, strict=True):
        result[j] = q
    rank = model.check(result, positive_dyadic_block)
    return result, rank

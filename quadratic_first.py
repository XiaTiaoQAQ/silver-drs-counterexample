"""Exact all-level certificate for a quadratic first term and an arbitrary second term."""
from math import comb
from exact import Q2, ZERO, ONE, RHO, dot, positive_principal_block, silver_steps


class Laurent(dict):
    """Finite Laurent polynomial in t over Q(sqrt(2)). Only t is inverted."""

    @staticmethod
    def scalar(x):
        if isinstance(x, Laurent):
            return x
        v = x if isinstance(x, Q2) else Q2(x)
        return Laurent({0: v}) if v != ZERO else Laurent()

    def __add__(self, other):
        out = Laurent(self)
        for degree, value in self.scalar(other).items():
            new = out.get(degree, ZERO) + value
            if new == ZERO:
                out.pop(degree, None)
            else:
                out[degree] = new
        return out

    __radd__ = __add__

    def __neg__(self):
        return Laurent({i: -v for i, v in self.items()})

    def __sub__(self, other):
        return self + (-self.scalar(other))

    def __rsub__(self, other):
        return self.scalar(other) + (-self)

    def __mul__(self, other):
        result = Laurent()
        for i, a in self.items():
            for j, b in self.scalar(other).items():
                result = result + Laurent({i + j: a * b})
        return result

    __rmul__ = __mul__


def boundary(s, invs, w, e, d, u, c):
    """Lower bound on the interpolation sum with starting state w and final state e."""
    initial = w - e
    total = u + c * (s - 1) * e
    return ((initial * initial) * Q2(-4, 0, 25)
            + (invs * Q2(77, 0, 100)) * initial * initial
            + (s * s * Q2(1, 0, 5) + s * Q2(53, 0, 20)) * d * d
            + invs * Q2(7, 0, 25) * total * total
            - invs * Q2(1, 0, 5) * initial * total
            + (d * total) * Q2(3, 0, 10)
            - c * (s - 1) * e * d - (1 - c) * e * u)


def combine(s, h, ym, ye, qm, qe, right_sum):
    return ((ym + ye) * right_sum * RHO + (ym - ye) * qe * RHO
            + s * (ye - ym) * qm - h * ym * qm)


def interpolation_sum(w, d, h, c):
    """Compute the internal sum E from the definition of the recursive edge weights."""
    if len(w) == 1:
        return ZERO
    split = len(w) // 2
    pivot = split - 1
    s = ONE + sum(h[:pivot], ZERO)
    y = [(1 - c) * x - z for x, z in zip(w, d)]
    q = [z - c * x for x, z in zip(w, d)]
    left = interpolation_sum(w[:split], d[:split], h[:pivot], c)
    right = interpolation_sum(w[split:], d[split:], h[split:], c)
    return left + RHO * RHO * right + combine(
        s, h[pivot], y[pivot], y[-1], q[pivot], q[-1], dot(h[split:], q[split:-1]))


def matrix_of_form(n, form, one, zero, half):
    basis = [[one if i == j else zero for j in range(n)] for i in range(n)]
    diag = [form(v) for v in basis]
    result = [[zero for _ in range(n)] for _ in range(n)]
    for i in range(n):
        result[i][i] = diag[i]
        for j in range(i):
            pair = [a + b for a, b in zip(basis[i], basis[j])]
            cross = (form(pair) - diag[i] - diag[j]) * half
            result[i][j] = result[j][i] = cross
    return result


CAP = Q2(-1, 2)
C = CAP / (ONE + CAP)
HALF = ONE / 2


def finite_form(k, seed):
    h = silver_steps(k)
    s = 1 + sum(h, ZERO)
    n = len(h) + 1

    def form(v):
        # Translation of the end state to zero removes the exact null direction
        # for E - boundary. For the short terminal checks all states are free.
        w = v[:-1] + ([ZERO] if seed else [])
        d = [(x - y) / hi for x, y, hi in zip(w, w[1:], h)] + [v[-1]]
        q = [di - C * wi for di, wi in zip(d, w)]
        E = interpolation_sum(w, d, h, C)
        if seed:
            return E - boundary(s, ONE / s, w[0], ZERO, d[-1], dot(h, q[:-1]), C)
        y = (1 - C) * w[-1] - d[-1]
        return w[0] * w[0] / 2 + E - (s + 1) * y * q[-1] - s * CAP * y * y

    return matrix_of_form(n if seed else n + 1, form, ONE, ZERO, HALF)


def polynomial_forms():
    t, it = Laurent({1: ONE}), Laurent({-1: ONE})
    one, zero = Laurent.scalar(ONE), Laurent()
    c = Laurent.scalar(C)
    s, invs = it * it, t * t
    h = one + s * (ONE / RHO)

    def glue(v):
        w, d, u, m, z, right_sum = v
        w, d, u = w * it, d * t, u * it
        m, z, right_sum = m * t, z * invs, right_sum * it
        qm, qe = z - c * m, d
        ym, ye = (one - c) * m - z, -d
        left_sum = u - h * qm - right_sum
        left = boundary(s, invs, w, m, z, left_sum, c)
        right = boundary(s, invs, m - h * z, zero, d, right_sum, c)
        parent = boundary(s * RHO, invs * (ONE / RHO), w, zero, d, u, c)
        return left + right * (RHO * RHO) + combine(s, h, ym, ye, qm, qe, right_sum) - parent

    def terminal(v):
        w, e, d, u = v
        e, d, u = e * t, d * invs, u * it
        y, q = (one - c) * e - d, d - c * e
        return (boundary(s, invs, w, e, d, u, c) + w * w * HALF
                - (s + one) * y * q - s * CAP * y * y)

    return [matrix_of_form(n, form, one, zero, HALF) for n, form in ((6, glue), (4, terminal))]


def bernstein_check(mat, degree=8):
    """Positive Bernstein coefficient matrices imply positivity on the whole interval."""
    end = Q2(27, 0, 100)
    powers = [ONE]
    for _ in range(degree):
        powers.append(powers[-1] * end)
    for row in mat:
        for polynomial in row:
            if any(i < 0 or i > degree for i in polynomial):
                raise ValueError("Unexpected Laurent degree after the singular terms cancel")
    for j in range(degree + 1):
        weights = [powers[i] * Q2(comb(j, i), 0, comb(degree, i)) for i in range(j + 1)]
        coeff = [[sum((poly.get(i, ZERO) * z for i, z in enumerate(weights)), ZERO)
                  for poly in row] for row in mat]
        positive_principal_block(coeff)


def main():
    for k in (1, 2):
        positive_principal_block(finite_form(k, False))
    positive_principal_block(finite_form(3, True))
    if not ((RHO * RHO * RHO) * Q2(729, 0, 10000) - ONE).positive():
        raise ValueError("The Bernstein interval does not include the level-three starting value")
    for mat in polynomial_forms():
        bernstein_check(mat)
    print("Verified the two short endpoint forms, the 8-dimensional induction seed, and")
    print("all 18 Bernstein matrices for gluing and termination, over Q(sqrt(2)).")


if __name__ == "__main__":
    main()

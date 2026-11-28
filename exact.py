"""Arithmetic in the ordered field Q(sqrt(2)), with no floating-point comparisons."""
from dataclasses import dataclass
from math import gcd, isqrt


@dataclass(frozen=True, slots=True)
class Q2:
    """The number (a + b sqrt(2)) / d, stored in lowest terms with d positive."""

    a: int = 0
    b: int = 0
    d: int = 1

    def __post_init__(self):
        if not all(type(x) is int for x in (self.a, self.b, self.d)):
            raise TypeError("field coefficients must be integers")
        if not self.d:
            raise ZeroDivisionError
        factor = gcd(gcd(self.a, self.b), self.d)
        if self.d < 0:
            factor = -factor
        if factor != 1:
            for name in ("a", "b", "d"):
                object.__setattr__(self, name, getattr(self, name) // factor)

    def __add__(self, other):
        v = other if isinstance(other, Q2) else Q2(other)
        return Q2(self.a * v.d + v.a * self.d, self.b * v.d + v.b * self.d, self.d * v.d)

    __radd__ = __add__

    def __neg__(self):
        return Q2(-self.a, -self.b, self.d)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        v = other if isinstance(other, Q2) else Q2(other)
        return Q2(self.a * v.a + 2 * self.b * v.b, self.a * v.b + self.b * v.a, self.d * v.d)

    __rmul__ = __mul__

    def __truediv__(self, other):
        v = other if isinstance(other, Q2) else Q2(other)
        return self * Q2(v.a * v.d, -v.b * v.d, v.a * v.a - 2 * v.b * v.b)

    def positive(self):
        a, b = self.a, self.b
        if a >= 0 and b >= 0:
            return bool(a or b)
        if a <= 0 and b <= 0:
            return False
        return a * a > 2 * b * b if a > 0 else 2 * b * b > a * a

    def triple(self):
        return [self.a, self.b, self.d]


ZERO, ONE, RHO = Q2(), Q2(1), Q2(1, 1)


def silver_steps(k):
    if k < 0:
        raise ValueError("negative silver level")
    steps = []
    power = ONE / RHO
    for _ in range(k):
        steps = steps + [ONE + power] + steps
        power *= RHO
    return steps


def dot(x, y):
    return sum((a * b for a, b in zip(x, y, strict=True) if a != ZERO and b != ZERO), ZERO)


def positive_principal_block(matrix):
    """Prove positive definiteness by positive successive leading principal minors (Bareiss)."""
    a = [row[:] for row in matrix]
    n = len(a)
    previous = ONE
    for k in range(n):
        pivot = a[k][k]
        if not pivot.positive():
            raise ValueError(f"Principal minor {k + 1} is not positive")
        for i in range(k + 1, n):
            for j in range(i, n):
                value = (pivot * a[i][j] - a[i][k] * a[k][j]) / previous
                a[i][j] = a[j][i] = value
        previous = pivot
    return n


def _dyadic_floor(value, unit):
    """Return floor(unit * value) for a positive integer unit."""
    radical = value.b * unit
    root = isqrt(2 * radical * radical)
    # sqrt(2) times a nonzero integer is irrational, so floor(-x) = -1-floor(x).
    if radical < 0:
        root = -1 - root
    return (value.a * unit + root) // value.d


def positive_dyadic_block(matrix):
    """Prove positive definiteness by a strictly diagonally dominant congruence."""
    n = len(matrix)
    unit = 1 << 80
    lower = [[_dyadic_floor(value, unit) for value in row] for row in matrix]

    # Construct an integer change of basis. Only the final dominance test
    # certifies the matrix. Rounding during the construction is unrestricted.
    factor = [[0] * n for _ in range(n)]
    change = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            value = lower[i][j] * unit - sum(
                factor[i][k] * factor[j][k] for k in range(j))
            if i == j:
                if value < 1:
                    raise ValueError("nonpositive pivot in the dyadic construction")
                factor[i][j] = isqrt(value)
            else:
                factor[i][j] = value // factor[j][j]
        change[i][i] = unit ** 2 // factor[i][i]
        for j in range(i):
            product = sum(factor[i][k] * change[k][j] for k in range(j, i))
            change[i][j] = -product // factor[i][i]

    # If S is the input and A = floor(unit*S), every entry of unit*S-A
    # lies in [0,1). Congruence by T=change thus introduces a row-i error
    # with l1 norm at most ||T_i||_1 times the sum of all row l1 norms.
    left = [[sum(change[i][k] * lower[k][j] for k in range(i + 1))
             for j in range(n)] for i in range(n)]
    norms = [sum(map(abs, row)) for row in change]
    total = sum(norms)
    for i in range(n):
        row = [sum(left[i][k] * change[j][k] for k in range(j + 1))
               for j in range(n)]
        margin = row[i] - sum(abs(value) for j, value in enumerate(row) if j != i)
        if margin <= norms[i] * total:
            raise ValueError("dyadic enclosure does not prove strict diagonal dominance")
    # T*S*Tᵀ is symmetric positive definite, which also implies T is invertible.
    return n


def positive_interval_block(matrix, precision=512):
    """Certify positive pivots by outward-rounded dyadic symmetric elimination."""
    unit = 1 << precision
    n = len(matrix)
    low = [[_dyadic_floor(x, unit) for x in row] for row in matrix]
    high = [[x + 1 for x in row] for row in low]
    for k in range(n):
        pivot_lo, pivot_hi = low[k][k], high[k][k]
        if pivot_lo <= 0:
            raise ValueError(f"interval for pivot {k + 1} does not certify positivity")
        for i in range(k + 1, n):
            a, b = low[k][i], high[k][i]
            for j in range(i, n):
                c, d = low[k][j], high[k][j]
                products = (a*c, a*d, b*c, b*d)
                left, right = min(products), max(products)
                # The scale of a*b/pivot is already one dyadic unit.
                lower = left // (pivot_hi if left >= 0 else pivot_lo)
                upper = -((-right) // (pivot_lo if right >= 0 else pivot_hi))
                low[i][j] -= upper
                high[i][j] -= lower
    return n

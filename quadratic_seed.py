"""Enclose the seven-level two-projection polynomial by integer interval arithmetic."""

from dataclasses import dataclass
from math import isqrt

BITS = 72
UNIT = 1 << BITS


@dataclass(frozen=True, slots=True)
class Interval:
    lo: int
    hi: int

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other):
        values = (self.lo * other.lo, self.lo * other.hi, self.hi * other.lo, self.hi * other.hi)
        return Interval(min(values) // UNIT, -(-max(values) // UNIT))

    def root(self):
        if self.lo < 0:
            raise ValueError("negative square-root argument")
        low = isqrt(self.lo * UNIT)
        high = isqrt(self.hi * UNIT)
        return Interval(low, high + (high * high < self.hi * UNIT))


ZERO = Interval(0, 0)
ONE = Interval(UNIT, UNIT)
HALF = Interval(UNIT // 2, UNIT // 2)
TWO = Interval(2 * UNIT, 2 * UNIT)
ROOT = TWO.root()
RHO = ONE + ROOT
A = ONE - HALF * ROOT
STEPS = []
factor = ROOT - ONE
SCALE = ONE
for _ in range(7):
    STEPS.append(ONE + factor)
    factor = factor * RHO
    SCALE = SCALE * RHO


def multiply(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)


def seed_bound(b):
    """Return an upper bound (scaled by UNIT) on s² times the squared Frobenius norm."""
    z = (b * (ONE - b)).root()
    # T=(I-B A)/2 with A=diag(-a,1), B=2vv^T-I, v=(sqrt(b),sqrt(1-b)).
    T = (HALF * (ONE + A * (TWO * b - ONE)), ZERO - z, A * z, b)
    ident = (ONE, ZERO, ZERO, ONE)
    p = ident
    for h in STEPS:
        step = tuple(e - h * t for e, t in zip(ident, T))
        p = multiply(multiply(p, p), step)
    return sum(max(abs(x.lo), abs(x.hi)) ** 2 for x in p) * SCALE.hi**2


def verify():
    pending = [(UNIT // 128, UNIT - UNIT // 128, 0)]
    leaves = max_depth = 0
    largest = 0
    while pending:
        lo, hi, depth = pending.pop()
        bound = seed_bound(Interval(lo, hi))
        if bound <= UNIT**4:
            largest = max(largest, bound)
            leaves += 1
            max_depth = max(max_depth, depth)
        else:
            middle = (lo + hi) // 2
            if not lo < middle < hi:
                raise ArithmeticError("unresolved parameter interval")
            pending.extend([(lo, middle, depth + 1), (middle, hi, depth + 1)])
    return leaves, max_depth, (largest * 1000 + UNIT**4 - 1) // UNIT**4


def ratio(numerator, denominator=1):
    return Interval(numerator * UNIT // denominator, -(-numerator * UNIT // denominator))


def positive_divide(x, y):
    if x.lo < 0 or y.lo <= 0:
        raise ArithmeticError("positive interval division required")
    return Interval(x.lo * UNIT // y.hi, -(-x.hi * UNIT // y.lo))


def limiting_series(y):
    """Enclose the negative log of the product and the signed derivative test.

    The second return value is y times the logarithmic derivative of the full
    limiting rate, including its initial factor 2y.
    """
    inverse = ROOT - ONE
    z = y * inverse * inverse
    power = ONE
    ratio_power = ONE
    cost = ZERO
    loss = ZERO
    for n in range(1, 23):
        power = power * z
        ratio_power = ratio_power * inverse
        term = positive_divide(TWO * power, ONE - TWO * ratio_power)
        cost = cost + positive_divide(term, ratio(n))
        loss = loss + term
    tail = positive_divide(TWO * power * z, (ONE - TWO * inverse) * (ONE - z))
    error = Interval(0, tail.hi)
    return cost + error, ONE - (loss + error)


def verify_limit():
    """Bracket the unique maximizing frequency and the limiting worst-case ratio."""
    left = ratio(48855933455648, 10**14)
    right = ratio(48855933455649, 10**14)
    if limiting_series(left)[1].lo <= 0 or limiting_series(right)[1].hi >= 0:
        raise ArithmeticError("maximizer was not bracketed")
    y = Interval(left.lo, right.hi)
    cost = limiting_series(y)[0]
    if cost.hi >= UNIT:
        raise ArithmeticError("alternating-series domain exceeded")
    term = total = ONE
    for n in range(1, 23):
        term = positive_divide(term * cost, ratio(n))
        total = total - term if n % 2 else total + term
    next_term = positive_divide(term * cost, ratio(23))
    value = TWO * y * (total - Interval(0, next_term.hi))
    lower = ratio(36369174607, 10**11)
    upper = ratio(36369174609, 10**11)
    if value.lo <= lower.hi or value.hi >= upper.lo:
        raise ArithmeticError("limiting ratio outside announced interval")
    return "0.36369174607 < limiting quadratic ratio < 0.36369174609"


if __name__ == "__main__":
    leaves, depth, bound = verify()
    print(
        f"Level 7, [1/128,127/128], {leaves} intervals, depth {depth}, squared scaled norm <= {bound}/1000."
    )
    print(verify_limit())

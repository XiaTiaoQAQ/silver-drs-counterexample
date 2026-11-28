"""Expand the actual trajectory and check its supporting planes in ambient coordinates.

This implementation uses only the Python standard library. Interval endpoints
are integers in units of 2^-224. It reads the certificate independently of the
quadratic-field checker. Every sample is tested against every
candidate plane of its function, including the zero plane.
"""
import argparse
from dataclasses import dataclass
from fractions import Fraction
from math import isqrt
import json
from pathlib import Path

UNIT = 1 << 224


@dataclass(frozen=True, slots=True)
class I:
    lo: int
    hi: int

    def __add__(self, b):
        return I(self.lo+b.lo, self.hi+b.hi)

    def __sub__(self, b):
        return I(self.lo-b.hi, self.hi-b.lo)

    def __mul__(self, b):
        products = (self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi)
        return I(min(products)//UNIT, -(-max(products)//UNIT))

    def inv(self):
        if self.lo <= 0:
            raise ValueError("A strictly positive divisor is required")
        return I(UNIT**2//self.hi, -(-(UNIT**2)//self.lo))


def fraction(n, d=1):
    f = Fraction(n) / d
    return I(f.numerator*UNIT//f.denominator, -(-f.numerator*UNIT//f.denominator))


zero, one, two = (fraction(i) for i in range(3))
root = isqrt(2*UNIT**2)
sqrt2 = I(root, root+1)
rho = one+sqrt2


def steps(k):
    h = []
    bridge_power = rho.inv()
    for _ in range(k):
        h = h+[one+bridge_power]+h
        bridge_power = bridge_power*rho
    return h


def vector_mul(s, v):
    return tuple(s*x for x in v)


def vector_sub(u, v):
    return tuple(x-y for x, y in zip(u, v, strict=True))


def inner(u, v):
    return sum((x*y for x, y in zip(u, v, strict=True)), zero)


@dataclass(frozen=True, slots=True)
class Row:
    site: int
    x: tuple
    p: tuple
    value: I
    cost: I


def row(site, x, p, value):
    return Row(site, x, p, value, inner(p, x)-value)


def verify_all(samples, width):
    # All disjoint supports have zero inner product in these ambient coordinates.
    # Iterate over those pairs too, using the already computed lower bounds.
    for target in samples:
        if target.value.lo <= 0:
            raise ValueError("The zero plane exceeds a sampled value")
        for source in samples:
            if source is target:
                continue
            start = max(source.site, target.site)
            end = min(source.site, target.site)+2
            bound = source.cost.lo+target.value.lo
            if start < end:
                offset = width*(start-source.site)
                at = width*(start-target.site)
                length = width*(end-start)
                product = inner(source.p[offset:offset+length], target.x[at:at+length])
                upper = product.hi
            else:
                upper = 0
            if bound <= upper:
                raise ValueError(f"Uncertified support between sites {source.site} and {target.site}")
        if target.cost.lo <= 0:
            raise ValueError("A nonzero plane exceeds zero at the origin")
    return (len(samples)+1)**2


def replay(data):
    width, n = data["site_dimension"], 1 << data["block_level"]
    blocks = 1 << data["doublings"]
    k = data["doublings"] + data["block_level"]
    full = steps(k)
    L, a, beta = map(fraction, (data["smoothness"], data["return_scale"], data["residual_fraction"]))
    if L.lo <= 0 or (two*sqrt2-one-L).lo <= 0:
        raise ValueError("Invalid smoothness cap")
    coord, heights = data["coordinate_denominator"], data["height_denominator"]

    def read_pair(v):
        if len(v) != 2 or any(len(site) != width for site in v):
            raise ValueError("Incorrect pair of site vectors")
        return tuple(fraction(j, coord) for site in v for j in site)

    direction = (one,)+(zero,)*(width-1)
    w = [direction+(zero,)*width] + [read_pair(v) for v in data["inner_states"]]
    w.append((zero,)*width+vector_mul(zero-a, direction))
    p = [read_pair(v) for v in data["first_gradients"]]
    t = read_pair(data["terminal_gradient"])
    first_values = [fraction(v, heights) for v in data["first_heights"]]
    second_values = [fraction(v, heights) for v in data["second_heights"]]
    first, second = [], []
    radius = one
    for j in range(blocks):
        for i in range(n):
            at = n*j+i
            wi, pi = vector_mul(radius, w[i]), vector_mul(radius, p[i])
            if i+1 < n:
                di = vector_mul(full[at].inv(), vector_sub(wi, vector_mul(radius, w[i+1])))
            else:
                di = vector_mul(beta, wi)
            x = vector_sub(wi, pi)
            y = vector_sub(x, di)
            z = vector_sub(x, vector_mul(L.inv(), pi))
            q = vector_sub(di, pi)
            first.append(row(j, z, pi, radius*radius*first_values[i]))
            second.append(row(j, y, q, radius*radius*second_values[i]))
        ti = vector_mul(radius, t)
        first.append(row(j, vector_sub(y, vector_mul(L.inv(), ti)), ti,
                         radius*radius*first_values[-1]))
        if j+1 < blocks:
            radius = radius*a*(beta*full[n*(j+1)-1]-one)
            if radius.lo <= 0:
                raise ValueError("A block radius is not positive")
    checks = verify_all(first, width) + verify_all(second, width)
    gap = first[-1].value + inner(first[-1].p, first[-1].p)*(two*L).inv() + second[-1].value
    mass = sum(full, one)
    ratio = fraction(4)*mass*gap
    if ratio.lo <= UNIT:
        raise ValueError("This trace does not certify a strict counterexample")
    digit = 10**9
    lo, hi = ratio.lo*digit//UNIT, -(-ratio.hi*digit//UNIT)
    print(f"{len(full)+1} queries, {checks} ordered support pairs including the origin and diagonals")
    print(f"{lo//digit}.{lo%digit:09d} <= actual ratio <= {hi//digit}.{hi%digit:09d}")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("certificate", nargs="?", type=Path,
                    default=Path(__file__).resolve().parent/"certificates"/"counterexample.json")
    replay(json.loads(ap.parse_args().certificate.read_text()))

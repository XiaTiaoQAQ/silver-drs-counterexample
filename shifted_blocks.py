"""Verify a silver DRS counterexample using exact arithmetic in Q(sqrt(2)).

Each query is supported on two consecutive, mutually orthogonal copies of
R^d. A row in either support list is (point, subgradient, function value)
before scaling and translation along the copies. See paper/shifted-blocks.tex.
"""
import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path

from exact import ONE, Q2, RHO, ZERO, dot, silver_steps


def rational(value):
    q = Fraction(value)
    return Q2(q.numerator, 0, q.denominator)


def mul(a, v):
    return tuple(tuple(a*x for x in site) for site in v)


def sub(v, u):
    return tuple(tuple(x-y for x, y in zip(left, right, strict=True))
                 for left, right in zip(v, u, strict=True))


def inner(v, u):
    return dot(v[0], u[0]) + dot(v[1], u[1])


def power(x, exponent):
    result = ONE
    while exponent:
        if exponent % 2:
            result *= x
        exponent //= 2
        if exponent:
            x *= x
    return result


def require(condition, message):
    if not condition:
        raise ValueError(message)


@dataclass(frozen=True)
class Sample:
    point: tuple
    slope: tuple
    value: Q2

    @property
    def cost(self):
        return inner(self.slope, self.point) - self.value


def rows(data):
    k = data["block_level"]
    n = 1 << k
    size = data["site_dimension"]
    denominator = data["coordinate_denominator"]
    height_denominator = data["height_denominator"]
    require(k >= 1 and size > 0 and denominator > 0 and height_denominator > 0,
            "Invalid block or integer scale")

    def pair(nums):
        require(len(nums) == 2 and all(len(v) == size for v in nums), "Wrong site shape")
        return tuple(tuple(Q2(x, 0, denominator) for x in v) for v in nums)

    L = rational(data["smoothness"])
    a = rational(data["return_scale"])
    beta = rational(data["residual_fraction"])
    require(L.positive() and (2*RHO-3-L).positive(), "Smoothness outside the open interval")
    require(a.positive() and beta.positive() and not (beta-1).positive(), "Bad return")
    u = (ONE,) + (ZERO,) * (size-1)
    zero = (ZERO,) * size
    w = [(u, zero), *map(pair, data["inner_states"]), mul(-a, (zero, u))]
    p = list(map(pair, data["first_gradients"]))
    t = pair(data["terminal_gradient"])
    h = silver_steps(k)
    require(len(w) == len(p) == n, "Wrong number of queries")
    d = [mul(ONE/step, sub(v, nxt)) for v, nxt, step in zip(w[:-1], w[1:], h, strict=True)]
    d.append(mul(beta, w[-1]))
    q = [sub(di, pi) for di, pi in zip(d, p)]
    x = [sub(wi, pi) for wi, pi in zip(w, p)]
    y = [sub(xi, di) for xi, di in zip(x, d)]
    z = [sub(xi, mul(ONE/L, pi)) for xi, pi in zip(x, p)]
    z.append(sub(y[-1], mul(ONE/L, t)))

    def samples(points, slopes, heights):
        return [Sample(pos, slope, Q2(height, 0, height_denominator))
                for pos, slope, height in zip(points, slopes, heights, strict=True)]

    first = samples(z, p + [t], data["first_heights"])
    second = samples(y, q, data["second_heights"])
    objective = first[-1].value + inner(t, t)/(2*L) + second[-1].value
    return h, w, d, first, second, objective


def supports(samples, factors):
    """After dividing by two positive block scales, all pair tests are local."""
    count = 0
    for i, source in enumerate(samples):
        c = source.cost
        require(c.positive() and source.value.positive(), f"Bad origin support at {i}")
        for j, target in enumerate(samples):
            v = target.value
            if i != j:
                require((c+v-inner(source.slope, target.point)).positive(),
                        f"Bad support within one block at {i},{j}")
                count += 1
            forward = dot(source.slope[1], target.point[0])
            backward = dot(source.slope[0], target.point[1])
            for level, eta in enumerate(factors):
                require((c/eta + eta*v - forward).positive(),
                        f"Bad forward support at {level},{i},{j}")
                require((eta*c + v/eta - backward).positive(),
                        f"Bad backward support at {level},{i},{j}")
                count += 2
    return count + 2*len(samples)


def decimal_interval(value, digits):
    """Enclose a nonnegative algebraic number between exact adjacent decimals."""
    scale = 10**digits
    low, high = 0, scale
    require(not (-value).positive(), "Negative quantity for interval")
    while (value-Q2(high, 0, scale)).positive():
        high *= 2
    while high-low > 1:
        mid = (high+low)//2
        if (value-Q2(mid, 0, scale)).positive():
            low = mid
        else:
            high = mid
    def fmt(x):
        return f"{x//scale}.{x%scale:0{digits}d}"
    return f"[{fmt(low)}, {fmt(high)}]"


def verify(data):
    k, extra = data["block_level"], data["doublings"]
    require(extra > 0, "Expected more than one copy")
    h, w, d, first, second, base_value = rows(data)
    a, beta = rational(data["return_scale"]), rational(data["residual_fraction"])
    n, copies = 1 << k, 1 << extra
    full = silver_steps(k+extra)
    bridges = [ONE + power(RHO, k+j-1) for j in range(extra)]
    factors = [a*(beta*step - 1) for step in bridges]
    require(all(z.positive() for z in factors), "A block scale is not positive")
    for index, step in enumerate(full):
        block, i = divmod(index, n)
        if i+1 < n:
            require(step == h[i] and sub(w[i], mul(step, d[i])) == w[i+1],
                    f"Incorrect update {index+1}")
        else:
            j = ((block+1) & -(block+1)).bit_length()-1
            after = sub(w[-1], mul(step, d[-1]))
            require(step == bridges[j] and after == mul(factors[j], (w[0][1], w[0][0])),
                    f"Incorrect bridge {index+1}")
    checks = supports(first, factors) + supports(second, factors)
    last_scale = ONE
    for j, eta in enumerate(factors):
        last_scale *= power(eta, 1 << (extra-1-j))
    observed = last_scale*last_scale*base_value
    bound = ONE/(4*power(RHO, k+extra))
    require((observed-bound).positive(), "The original conjectured bound holds on this data")
    next_factor = a*(beta*(ONE+power(RHO, k+extra-1))-ONE)
    extendible = ((last_scale-ONE).positive() and (next_factor-ONE).positive()
                  and all((next_factor*target.value-dot(source.slope[1], target.point[0])).positive()
                          and (next_factor*source.cost-dot(source.slope[0], target.point[1])).positive()
                          for table in (first, second) for source in table for target in table))
    return {"queries": n*copies, "updates": len(full), "extendible": extendible,
            "dimension": data["site_dimension"]*(copies+1),
            "support_checks": checks, "observed": observed, "bound": bound,
            "ratio": observed/bound}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    default = Path(__file__).resolve().parent / "certificates" / "counterexample.json"
    parser.add_argument("certificate", nargs="?", type=Path, default=default)
    args = parser.parse_args()
    data = json.loads(args.certificate.read_text())
    result = verify(data)
    print(f"gamma = 1, L = {data['smoothness']}, unit initial radius, optimum and fixed point = 0")
    print(f"{result['queries']} queries, {result['updates']} exact silver updates, dimension {result['dimension']}")
    print(f"{result['support_checks']} strict support tests after orthogonal block reduction")
    print("Last objective gap", decimal_interval(result["observed"], 12))
    print("Conjectured upper bound", decimal_interval(result["bound"], 12))
    print("Ratio", decimal_interval(result["ratio"], 9))
    if result["extendible"]:
        print("Every larger dyadic horizon admits an extension with a larger last objective gap.")


if __name__ == "__main__":
    main()

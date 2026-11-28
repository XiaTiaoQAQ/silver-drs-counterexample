"""Exact replay of a dyadic block that returns along the negative initial ray.

JSON keys are k, L, w0, p, q, tip, a and rate. The last two certify
w_end = -a*w0 and d_end = rate*w_end. Vectors contain integers or
[a,b,d] for (a+b*sqrt(2))/d. Only silver schedules can be supplied by file.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
import json
from pathlib import Path

from exact import ONE, RHO, ZERO, Q2, dot, silver_steps
from tangent_witness import scalar, scaled, sub
from trace_extrema import trace


def supports_on_rays(points, gradients):
    """Check convex interpolation on all nonnegative multiples of every input."""
    diagonal = [dot(p, x) for p, x in zip(gradients, points, strict=True)]
    if any((-v).positive() for v in diagonal):
        raise ValueError("A ray has negative radial derivative")
    for i, p in enumerate(gradients):
        for j, x in enumerate(points):
            value = dot(p, x)
            if value.positive() and (value*value - diagonal[i]*diagonal[j]).positive():
                raise ValueError(f"Incompatible rays with source {i} and target {j}")


@dataclass(frozen=True)
class Return:
    mass: Q2
    radius_squared: Q2
    amplitude: Q2
    rate: Q2
    base_value: Q2

    def growth_factor(self):
        return self.amplitude * (self.mass*self.rate - RHO*(ONE-self.rate))

    def first_certified_doubling(self, lookahead=0):
        """The threshold proves termination of exact replay when the base is below the bound."""
        if lookahead < 0:
            raise ValueError("Lookahead must be nonnegative")
        s, a = self.mass, self.amplitude
        growth_proved = False
        level = 0
        while True:
            excess = 4*s*(a/self.amplitude)*(a/self.amplitude)*self.base_value - self.radius_squared
            if excess.positive():
                return level, excess
            joined = self.rate*(ONE+s/RHO)-ONE
            growth_proved = growth_proved or (a*RHO*joined-ONE).positive()
            if not self.base_value.positive() or not joined.positive():
                return None
            if not growth_proved and (level >= lookahead or not (s*self.rate*a-ONE).positive()):
                return None
            a = a*a*joined
            s *= RHO
            level += 1


def check_block(steps, L, w0, p, q, tip, a, rate):
    n, dim = len(steps)+1, len(w0)
    if not dim or len(p) != n or len(q) != n or any(len(z) != dim for z in [*p, *q, tip]):
        raise ValueError("Incorrect sample count or vector dimension")
    if not L.positive() or not (Q2(-1, 2)-L).positive():
        raise ValueError("Smoothness must lie in the open conjectured interval")
    if not a.positive() or not rate.positive() or (rate-ONE).positive() or not dot(w0, w0).positive():
        raise ValueError("The ray requires a nonzero start, positive amplitude, and rate in (0,1]")
    xs, ys = trace(w0, steps, p, q)
    end = [x+b for x, b in zip(xs[-1], p[-1], strict=True)]
    if end != scaled(w0, -a) or sub(xs[-1], ys[-1]) != scaled(end, rate):
        raise ValueError("The prescribed block does not return with the stated residual")
    first_points = [sub(x, scaled(b, ONE/L)) for x, b in zip(xs[1:], p, strict=True)]
    first_points.append(sub(ys[-1], scaled(tip, ONE/L)))
    supports_on_rays(first_points, [*p, tip])
    supports_on_rays(ys[1:], q)
    end_value = (dot(tip, ys[-1])+dot(q[-1], ys[-1]))/2
    return Return(ONE+sum(steps, ZERO), dot(w0, w0), a, rate, end_value)


def control():
    # f = 0 and g(x) = 9*x^2/2 give d(w) = 9*w/10 and y(w) = w/10.
    def quadratic(step):
        rate = Q2(9, 0, 10)
        end = ONE-step*rate
        return check_block([step], ONE, [ONE], [[ZERO], [ZERO]], [[rate], [rate*end]],
                           [ZERO], -end, rate)
    silver = quadratic(silver_steps(1)[0])
    if silver.first_certified_doubling(lookahead=4) is not None:
        raise AssertionError("The silver control should be below the amplification threshold")
    changed = quadratic(Q2(2))
    if not (changed.growth_factor()-ONE).positive():
        raise AssertionError("The changed first step should certify long-horizon growth")
    first_hit = changed.first_certified_doubling()
    if first_hit is None or first_hit[0] != 2 or not first_hit[1].positive():
        raise AssertionError("The changed first step must cross first at eight queries")
    # Replay the actual nonsilver schedule independently at each of these three horizons.
    block = [Q2(2)]
    for j in range(3):
        mass = ONE + sum(block, ZERO)
        w = ONE
        for step in block:
            w *= ONE - step*Q2(9, 0, 10)
        excess = 4*mass*Q2(9, 0, 200)*w*w-ONE
        if excess.positive() != (j == 2) or (j == 2 and excess != first_hit[1]):
            raise AssertionError("Direct quadratic replay and the return formula disagree")
        block = [*block, ONE+mass/RHO, *block]
    supports_on_rays([[ONE, ZERO], [ZERO, ONE]], [[ONE, ZERO], [ZERO, ZERO]])
    try:
        supports_on_rays([[ONE, ZERO], [ZERO, ONE]], [[ONE, Q2(2)], [ZERO, ONE]])
    except ValueError:
        pass
    else:
        raise AssertionError("Cross-ray interpolation accepted an incompatible pair")
    print("Silver control, nonsilver eight-query amplification, and incompatible rays checked exactly.")


def main():
    parser = ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--self-test", action="store_true")
    group.add_argument("--witness", type=Path)
    parser.add_argument("--lookahead", type=int, default=4,
                        help="additional joins to test before the growth threshold is certified")
    args = parser.parse_args()
    if args.self_test:
        control()
        return
    data = json.loads(args.witness.read_text())
    k = data["k"]
    if type(k) is not int or k < 1:
        raise ValueError("k must be a positive integer")
    def vec(row):
        return [scalar(x) for x in row]
    item = check_block(silver_steps(k), scalar(data["L"]), vec(data["w0"]),
                       [vec(z) for z in data["p"]], [vec(z) for z in data["q"]],
                       vec(data["tip"]), scalar(data["a"]), scalar(data["rate"]))
    hit = item.first_certified_doubling(args.lookahead)
    if hit is None:
        print("The block interpolates. The amplification criterion gives no strict violation.")
    else:
        j, excess = hit
        print(f"Strict original-interval violation at 2^({k}+{j}) queries.")
        print("Exact excess multiplied by four times the silver mass =", excess.triple())


if __name__ == "__main__":
    main()

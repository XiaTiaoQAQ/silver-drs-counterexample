"""Verify the sharp finite-horizon DRS upper certificates over Q(sqrt(2)). Python 3.10+."""
import argparse
from dataclasses import dataclass
from functools import partial
import json
from pathlib import Path

from exact import ONE, RHO, ZERO, Q2, dot, positive_dyadic_block, positive_interval_block, positive_principal_block, silver_steps

HERE = Path(__file__).resolve().parent
CONJECTURE_ENDPOINT = Q2(-1, 2)
SMOOTHNESS_CAPS = {
    **dict.fromkeys(range(1, 6), Q2(2)),
    6: CONJECTURE_ENDPOINT,
    7: Q2(17, 0, 16),
    8: Q2(1, 0, 16),
}
STABILITY_FLOOR = Q2(1, 0, 2**32)


@dataclass(frozen=True)
class Sample:
    point: tuple
    gradient: int   # -1 is the zero vector, all other values are Gram basis indices
    value: int      # -1 is the chosen zero function value at the optimum


class Model:
    """Normalized prox parameter one, with minimizer and both optimal slopes zero."""

    def __init__(self, k, smoothness=Q2(2)):
        if not smoothness.positive():
            raise ValueError("smoothness must be positive")
        self.interpolation = ONE / (2 * smoothness)
        h = silver_steps(k)
        self.n = n = len(h) + 1
        self.m = 2 * n + 2
        self.mass = ONE + sum(h, ZERO)
        expected = ONE
        for _ in range(k):
            expected *= RHO
        if expected != self.mass:
            raise ValueError("incorrect silver mass")
        self.bound = ONE / (4 * self.mass)
        origin = (ZERO,) * self.m
        smooth = [Sample(origin, -1, -1)]
        convex = [Sample(origin, -1, -1)]
        w = list(origin)
        w[0] = ONE
        for t in range(n):
            p, q = 1 + 2 * t, 2 + 2 * t
            x = w[:]
            x[p] -= ONE
            y = x[:]
            y[p] -= ONE
            y[q] -= ONE
            smooth.append(Sample(tuple(x), p, t))
            convex.append(Sample(tuple(y), q, n + 1 + t))
            if t < len(h):
                w[p] -= h[t]
                w[q] -= h[t]
        smooth.append(Sample(convex[-1].point, self.m - 1, n))
        self.edges = []
        for is_smooth, samples in ((True, smooth), (False, convex)):
            for i, left in enumerate(samples):
                for j, right in enumerate(samples):
                    # Omitted nonsmooth inequalities have zero multipliers.
                    if i != j and (is_smooth or j != 0):
                        self.edges.append((is_smooth, left, right))
        self.witness = [ZERO] * self.m
        self.witness[0] = 2 * self.mass
        for t in range(n):
            self.witness[2 + 2 * t] = ONE

    def terms(self, edge):
        """Entries of the symmetric matrix in one interpolation lower bound."""
        smooth, left, right = edge
        p, q = left.gradient, right.gradient
        if q >= 0:
            for j, (x, y) in enumerate(zip(left.point, right.point, strict=True)):
                if x != y:
                    half = (x - y) / 2
                    yield q, j, half
                    yield j, q, half
        if smooth:
            # Smooth convex interpolation contributes ||p_i - p_j||²/(2L).
            slopes = [(i, s) for i, s in ((p, 1), (q, -1)) if i >= 0]
            for i, a in slopes:
                for j, b in slopes:
                    yield i, j, self.interpolation * (a * b)

    def check(self, multipliers, check_block=positive_principal_block):
        if len(multipliers) != len(self.edges):
            raise ValueError("incorrect number of interpolation multipliers")
        balance = [ZERO] * (2 * self.n + 1)
        slack = [[ZERO] * self.m for _ in range(self.m)]
        slack[0][0] = self.bound
        for weight, edge in zip(multipliers, self.edges, strict=True):
            if weight == ZERO:
                continue
            if (-weight).positive():
                raise ValueError("negative interpolation multiplier")
            _, left, right = edge
            if left.value >= 0:
                balance[left.value] += weight
            if right.value >= 0:
                balance[right.value] -= weight
            for i, j, coeff in self.terms(edge):
                slack[i][j] += weight * coeff
        balance[self.n] += ONE
        balance[-1] += ONE
        if any(c != ZERO for c in balance):
            raise ValueError("function values do not cancel to the required objective")
        if any(slack[i][j] != slack[j][i] for i in range(self.m) for j in range(i)):
            raise ValueError("nonsymmetric slack")
        if any(dot(row, self.witness) != ZERO for row in slack):
            raise ValueError("the extremal instance is not in the kernel")
        # The first witness component is nonzero, so its span and {v[0]=0} span the Gram basis.
        block = [row[1:] for row in slack[1:]]
        # The positive shift gives a quantitative bound on deviations from the equality trajectory.
        for i, row in enumerate(block):
            row[i] -= STABILITY_FLOOR
        return check_block(block)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("levels", nargs="*", type=int, default=list(SMOOTHNESS_CAPS))
    parser.add_argument("--psd", choices=("auto", "bareiss", "dyadic", "interval"), default="auto",
                        help="auto uses Bareiss through N=64 and interval pivots above N=64")
    args = parser.parse_args()
    for k in args.levels:
        data = json.loads((HERE / "certificates" / f"level-{k}.json").read_text())
        expected = SMOOTHNESS_CAPS[k]
        declared = data.get("gamma_L_max")
        smoothness = Q2(*declared) if isinstance(declared, list) else Q2(declared)
        if data["level"] != k or smoothness != expected:
            raise ValueError("certificate does not match its parameters")
        model = Model(k, smoothness)
        method = ("bareiss" if k <= 6 else "interval") if args.psd == "auto" else args.psd
        interval_check = partial(positive_interval_block, precision=768 if k >= 8 else 512)
        check_block = {"bareiss": positive_principal_block, "dyadic": positive_dyadic_block,
                       "interval": interval_check}[method]
        rank = model.check([Q2(*triple) for triple in data["multipliers"]], check_block)
        print(f"N={model.n}: exact objective coefficients, PSD rank {rank}, "
              f"{len(model.edges)} interpolation multipliers, sharp bound {model.bound.triple()}, "
              "principal block > 2^-32 I.")


if __name__ == "__main__":
    main()

"""Independent PEPit formulation of Algorithm 2, retaining its original fixed-point normalization."""
import argparse
import json
from math import sqrt

from PEPit import PEP
from PEPit.functions import ConvexFunction, SmoothConvexFunction
from PEPit.primitive_steps import proximal_step


def probe(level, gamma_L, schedule):
    rho = 1 + sqrt(2)
    steps = []
    for j in range(level):
        steps = steps + [1 + rho ** (j - 1)] + steps
    if schedule == "unit":
        steps = [1.0] * len(steps)
    problem = PEP()
    f = problem.declare_function(SmoothConvexFunction, L=gamma_L)
    g = problem.declare_function(ConvexFunction)
    objective = f + g
    optimum = objective.stationary_point()
    fixed_point = optimum + f.gradient(optimum)
    w = problem.set_initial_point()
    problem.set_initial_condition((w - fixed_point) ** 2 <= 1)
    for h in steps:
        x, _, _ = proximal_step(w, f, 1)
        y, _, _ = proximal_step(2 * x - w, g, 1)
        w = w + h * (y - x)
    x, _, _ = proximal_step(w, f, 1)
    y, _, _ = proximal_step(2 * x - w, g, 1)
    problem.set_performance_metric(objective(y) - objective(optimum))
    value = problem.solve(wrapper="cvxpy", solver="CLARABEL", verbose=0,
                          tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9)
    normalization = 1 / (4 * (1 + sum(steps)))
    return {"N": len(steps) + 1, "gamma_L": gamma_L, "schedule": schedule,
            "status": problem.wrapper.prob.status, "PEP_estimate": float(value),
            "witness_value": normalization, "estimate_over_witness": float(value / normalization)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--levels", type=int, nargs="+", default=[1, 2, 3, 4])
    parser.add_argument("--gamma-L", type=float, default=1.82)
    parser.add_argument("--schedule", choices=["silver", "unit"], default="silver")
    args = parser.parse_args()
    if args.gamma_L <= 0 or min(args.levels) < 1:
        parser.error("gamma-L and levels must be positive")
    for k in args.levels:
        print(json.dumps(probe(k, args.gamma_L, args.schedule)), flush=True)

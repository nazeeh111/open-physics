"""Small cases with closed-form answers and deliberate certificate damage."""

from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory

import check


def reject(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise ValueError("invalid evidence accepted")


def known(roots, costs):
    data = dict(objects=roots, tolerance=0)
    idx = costs.index(min(costs))
    plan = dict(kind="exact", choice=idx)
    result = check.verify(data, plan)
    for (lo, hi), x in zip(result["all_costs"], costs, strict=True):
        check.demand(lo <= x <= hi, "pairing disagrees with analytic case")
    check.demand(result["strict"] == (costs.count(min(costs)) == 1), "strict optimum")
    return data, plan


def main():
    # (x^2-1)(x^2-1/4) has norm 1/4. The three products have norms
    # 9, 3/4 and 1 respectively. The reported costs are the squared ratios.
    data, plan = known([[-1, 0], ["-1/2", 0], [1, 0], ["1/2", 0]], [1296, 9, 16])
    reject(check.verify, data, dict(plan, choice=0))
    reject(check.verify, data, dict(plan, choice=True))
    reject(check.verify, data, dict(plan, claim=9))
    # x(x^2-1) has norm 2/(3 sqrt(3)). The two other splits each have
    # a pair norm of two and a singleton norm of two.
    known([[-1, 0], [1, 0], [0, 0]], [Q(27, 4), 108, 108])
    known([[0, 3], [0, 1], [0, 1], [0, 4]], [1, 1, 1])
    case = check.load(Path(__file__).resolve().parents[1] / "cases" / "degree-8-moving-4.json")
    data, plan = case["input"], case["plans"]["outer"]
    check.verify(data, plan)
    reject(check.verify, dict(data, tolerance=0), plan)
    reject(check.verify, dict(data, tolerance="1e-25"), plan)
    reject(check.verify, dict(data, objects=data["objects"][:-1]), plan)
    reject(check.verify, data, dict(plan, choice=(plan["choice"] + 1) % 3))
    for bad in ("constant", "leading", "shift", "collision", "count", "boundary", "size"):
        p = deepcopy(plan)
        disks = p["disks"]
        if bad == "constant":
            p["response"][0] = 0
        elif bad == "leading":
            p["response"][-1] = -1
        elif bad == "shift":
            disks[-1][0] = 4
        elif bad == "collision":
            disks[0] = disks[1]
        elif bad == "count":
            disks.pop()
        elif bad == "boundary":
            disks[-1][1] = disks[-1][2]
        else:
            disks[1][2] = -1
        reject(check.verify, data, p)
    with TemporaryDirectory() as folder:
        file = Path(folder) / "bad.json"
        for text in ['{"choice":1,"choice":2}', "0.1", "NaN"]:
            file.write_text(text, encoding="utf8")
            reject(check.load, file)
    print("Three analytic controls and 17 rejection checks passed.")

    # A compact input can have very large exact intermediate coordinates.
    # Check portability without changing the process-wide digit limit.
    import solve

    with TemporaryDirectory() as folder:
        dest = Path(folder) / "test.json"
        circle = {}
        circle["self"] = circle
        reject(solve.write, dest, circle)
        check.demand(not dest.exists(), "serialization error left a file")
        coefficients = solve.portable((Q(1, 10**4500), Q(3, 10)), Q("1e-8"))
        solve.write(dest, coefficients)
        check.demand(tuple(map(Q, check.load(dest))) == coefficients, "portable proposal")
    for x in (Q(1, 10**24), Q(7, 3 * 10**4800), Q(3, 5)):
        lo, hi = (Q(check.outward(x, direction)) for direction in (False, True))
        check.demand(0 < lo <= x <= hi and hi - lo <= x * Q(1, 10**17), "decimal enclosure")
    print("Serialization, recovery and tiny decimal enclosures passed.")


if __name__ == "__main__":
    main()

"""Read a certified feasible plan. No sampled scores or solver imports here.

The verifier reconstructs the cyclic alternative. Any different plan must
strictly improve its *continuous* cost by disjoint log bounds. A valid
record does not claim that the search followed any particular trajectory.
"""

from check import insist, nat

from chord import Chord
from mirrors import common_peak
from row_model import Model, initial, pack
from trials import logarithmic

FORMAT = "polished-counts-1"
STAGES = 2


def indices(full, cyclic, plan):
    """Witnesses are in this order, without duplicate rows."""
    return [full, *sorted((set(cyclic) | set(plan)) - {full})]


def total(plan, norms):
    lo = sum(n * norms[u].lo for u, n in plan.items())
    hi = sum(n * norms[u].hi for u, n in plan.items())
    return lo, hi


def unit(model, plan, norms):
    degree = sum(model.m)
    active = [row for row in plan if any(row)]

    def proportional(row):
        n = sum(row)
        return all(u * degree == m * n for u, m in zip(row, model.m, strict=True))

    if all(map(proportional, active)) or common_peak(model, active):
        return True
    if all(a <= 0 for a, h in model.z) or all(a >= 0 for a, h in model.z):
        return True
    ends = {norms[row].end for row in active}
    return None not in ends and len(ends) == 1


def verify(data, pool, record, bits, params):
    insist(
        type(record) is dict
        and set(record) == {"format", "bits", "slots", "stage", "witnesses"}
        and record["format"] == FORMAT,
        "invalid polish proof",
    )
    insist(type(record["bits"]) is int and record["bits"] == bits, "wrong precision")
    stage = nat(record["stage"])
    insist(stage <= STAGES, "invalid polish stage")
    model = Model(data, pool, bits)
    cyclic = initial(model)
    plan = model.check(record["slots"])
    insist(record["slots"] == pack(plan), "noncanonical table")
    insist(stage or cyclic == plan, "invalid initial plan")
    rows = indices(model.m, cyclic, plan)
    points = record["witnesses"]
    insist(type(points) is list and len(points) == len(rows), "wrong witness count")
    oracle = Chord(model.z, sum(model.m), model.b)
    norms = {}
    for row, point in zip(rows, points, strict=True):
        insist(type(point) is int, "noninteger norm witness")
        norms[row] = oracle.row(row, witness=point)
    cycle_lo, _ = total(cyclic, norms)
    insist(
        cyclic == plan or total(plan, norms)[1] < cycle_lo, "no certified improvement over cyclic"
    )
    full = norms[model.m]

    def report(table):
        lo, hi = total(table, norms)
        interval = [max(0, lo - full.hi), hi - full.lo]
        criterion = "feasible"
        if unit(model, table, norms):
            criterion = "unit"
            interval = [0, 0]
        elif model.q == 1:
            criterion = "forced"
        exact = criterion != "feasible"
        minimum = interval if exact else [0, interval[1]]
        insist(0 <= interval[0] <= interval[1], "inconsistent norm bounds")
        raw = {
            "log_full": [full.lo, full.hi],
            "log_K": {"denominator_power": model.b, "chosen": interval, "minimum": minimum},
            "rows": [
                {"times": count, "counts": list(row), "log_norm": [norms[row].lo, norms[row].hi]}
                for row, count in sorted(table.items())
            ],
            "criterion": criterion,
            "complete": exact,
            "exact_choice": exact,
        }
        return logarithmic(raw, model.k, params, bits)

    chosen = report(plan)
    base = chosen if cyclic == plan else report(cyclic)
    chosen.update(
        bits=bits,
        stage=stage,
        stages=STAGES,
        pending=stage < STAGES and not chosen["exact_choice"],
        row_order="pooled sites in order of first appearance",
        row_norms=len(rows) - 1,
        comparison={
            "baseline": "cyclic",
            "result": "retained" if cyclic == plan else "strict improvement",
            "chosen": base["chosen"],
            "log_K": base["log_K"]["chosen"],
            "range_runs": base["budget"]["range_runs"],
        },
        subdivision={
            "cells": sum(z.cells for z in norms.values()),
            "grid_power": oracle.grid.bit_length() - 1,
        },
    )

    def probe(row):
        z = norms[row]
        return {
            "lower_at": str(oracle.x(z.at)),
            "log_norm": [z.lo, z.hi],
            "endpoint": z.end,
            "cells": z.cells,
        }

    chosen["_probes"] = {
        "denominator_power": model.b,
        "full": probe(model.m),
        "rows": [probe(row) for row in sorted(plan)],
    }
    return chosen

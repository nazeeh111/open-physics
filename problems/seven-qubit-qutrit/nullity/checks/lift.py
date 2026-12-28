"""The marked minor proof, including a second pass on the remaining pairs."""

from branches import small, rotate, edges
from cells import Cells
from integer import eliminate
from sieve import context
from pauli import check


def run(case, active, mode):
    records = []

    def step(y, refine, method):
        m = Cells(y, refine, active)
        left, rounds, tag = eliminate(m, method)
        records.append([m.n, method, tag, [r[-1] for r in rounds]])
        if not left:
            check(tag != "open", "unclassified exit from elimination")
            return None
        return small(y, active, set(left))

    if mode in ("direct", "refined"):
        y = step(case, mode == "refined", -1)
    elif mode == "dynamic":
        y = step(case, True, 5)
    else:
        check(mode in ("split", "reduce", "double"), "lift method")
        y = small(case, active, edges(case)) if mode == "reduce" else step(case, True, -1)
        if y and mode in ("reduce", "double"):
            if y.t >= 0 and context(y.key)[1]:
                check(not active, "rotation with fixed planes")
                y = rotate(y)
            y = step(y, True, 5)
    check(y is None, ("unresolved minor system", case.key, case.t, active, records))
    return records

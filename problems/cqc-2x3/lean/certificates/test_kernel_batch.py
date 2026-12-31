"""Test the exact job partition on all 1,753 current addresses."""
from pathlib import Path
import sys
from collections import Counter

sys.path.insert(0, str(Path(__file__).resolve().parent))
import kernel_batch as k
from record_replay import require


def check(rows):
    expected = set(range(k.iv.WIDTH))-k.RESERVED
    groups = k.partition(rows, sorted(expected), 24)
    require(set(sum(groups, [])) == expected, "table coverage")
    for bad in [[0, 0], [0, 1, True], [72], [1292], [1299], [1307], [-1], [1753]]:
        try:
            k.partition(rows, bad, 1)
        except (ValueError, RuntimeError):
            pass
        else:
            raise ValueError("accepted invalid or repeated request")
    totals = Counter()
    for i, row in enumerate(rows):
        name, r, back, front = row
        require(bool(front) == (name[1] != "T"), name)
        n = k.count(k.matrix_tree(r["tree"]))
        require(n == r["leaves"], name)
        totals["leaves"] += n
        for s in [back, front]:
            if s is not None:
                require(k.cells(s) == k.count(k.read_tree(s)), name)
                totals["cells"] += k.cells(s)
                totals["directions"] += 1
        if i in expected:
            for mod, text in k.modules(i, row):
                require(text.endswith("\n") and text.count("#print axioms") == 1, mod)
                require(f"({i} : Address)" in text, mod)
                require("sorry" not in text and "native_decide" not in text, mod)
                if "Test.join" in text:
                    totals["split"] += 1
                totals["modules"] += 1
    require((totals["directions"], totals["cells"], totals["leaves"]) == (3226,516698,5608), totals)
    require(totals["modules"] == 3*len(expected), "proof count")
    print("Unassigned after excluding old, pilot and reserved addresses:", len(expected))
    print(dict(totals))
    print("Disjointness, totals and source structure passed. No arithmetic assertion follows.")


if __name__ == "__main__":
    check(k.archive(Path(sys.argv[1])))

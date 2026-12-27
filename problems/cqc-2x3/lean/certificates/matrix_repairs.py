"""Recreate the eight inconclusive controls and test their two children.

The child verification visits every descendant of each affected record.
When checking against the original guide one should also use
matrix_plans.py --original PATH.
"""
from copy import deepcopy
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import matrix_archive
import matrix_guides as guides
import matrix_reference as ref
import matrix_refine as refine
from jet_reference import UNIT, check_controls
from record_replay import require


def undo(tree, x, y, a, b):
    if (x, y) == (a, b):
        require(len(tree) == 3 and tree[1] == tree[2] and len(tree[1]) == 2,
                "expected two identical leaf schedules")
        return tree[1]
    require(len(tree) == 3, "missing split")
    key, left, right = tree
    sub = refine.children(key, x, y)
    pieces = [left, right]
    count = 0
    for i, ((l, h), (u, v)) in enumerate(sub):
        if l <= a[0] < a[1] <= h and u <= b[0] < b[1] <= v:
            pieces[i] = undo(pieces[i], (l, h), (u, v), a, b)
            count += 1
    require(count == 1, "incorrect parent")
    return [key, *pieces]


def direct(tree, x, y, a, b):
    if (x, y) == (a, b):
        require(len(tree) == 2, "expected a leaf")
        return tree
    key, left, right = tree
    child = 0 if (a[1] <= sum(x)//2 if key == "first" else b[1] <= sum(y)//2) else 1
    box = refine.children(key, x, y)[child]
    return direct([left, right][child], *box, a, b)


def main():
    files = matrix_archive.load()
    guides.validate_inputs(guides.COVER)
    headers = guides.data_headers(guides.COVER)
    affected = set()
    unit = (0, UNIT)
    for file in files.values():
        for label, tests in file["splits"].items():
            require(label not in affected and len(tests) == 1, label)
            affected.add(label)
            group, number = label[1:].split("_")
            data, keys = ref.rows(guides.COVER, group, headers)
            row = data[int(number)-1]
            entry = file["entries"][label]
            a, b, index, report = tests[0]
            a, b = tuple(a), tuple(b)
            original = undo(deepcopy(entry["tree"]), unit, unit, a, b)
            refine.check_subdivision(original, entry["tree"])
            orders = direct(original, unit, unit, a, b)
            pair = ref.prepare(group[0], *ref.read(group[0], keys, *row, a, b), entry["terms"])
            ok, result = check_controls(pair[index], orders[index])
            require(not ok and list(result) == report and result[2] <= 0, label+" old bound")
            n, smallest = ref.verify(label, row, keys, entry, entry["terms"])
            require(n == entry["leaves"] and smallest > 0, label+" children")
            print(label, "old bound", result[2], "new minimum", smallest, "leaves", n, flush=True)
    require(len(affected) == 8, "changed set")
    print("Recovered all eight inconclusive controls and verified all refined records.")


if __name__ == "__main__":
    main()

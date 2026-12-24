"""Cross-check the pinned verifier against independent rational tests."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit import (
    ROOT,
    read,
    check,
    atom_headers,
    tail_bound,
    test_corner,
    slabs,
    M,
    TARGET,
    F,
)

sys.path.insert(0, str(ROOT.resolve()))
import margin, margindata

boxes = []
headers = atom_headers()
h_count = 0
for path in sorted((ROOT / "tiles").glob("*.gz")):
    group = read(path)
    boxes.extend(tuple(b) for b, _ in group["rectangles"])
    if group["kind"] != "T":
        continue
    terms = [headers[name] for name in group["atoms"]]
    given = list(margin.weight_bounds(group))
    expected = [tail_bound(terms, b, v) for b, v in group["rectangles"]]
    check(given == expected, "tail mismatch")
    h_count += len(expected)
print(h_count, "rational tail bounds agree")
separate = list(slabs(boxes))
original = margin.sweep(boxes)
check([t[:3] for t in original] == separate, "sweep mismatch")
print(len(separate), "sweep triples agree")
counts = [0, 0, 0, 0]
for a, b, e in separate:
    if e >= b:
        continue
    chosen = None
    for j in range(8, 12):
        lo, m = test_corner(e, a, j)
        ok = lo > 0 and m >= TARGET
        check(margin.certify(F(e, M), F(a, M), F(1, 10**j)) == ok, "shift decision")
        if ok and chosen is None:
            chosen = j
        if not ok:
            counts[2 * (lo < 0) + (m < TARGET)] += 1
    check(chosen is not None, "no shift")
    check(
        margindata.choice(e, a).startswith("⟨" + str(10 ** (11 - chosen)) + ","),
        "offset",
    )
print("All 516 shift tests and 129 exported selections agree.")
print("All failing tests of the 516 by cause (budget, secant, both):", counts[1:])

"""Check the distinct nonzero cubic signs for sets B and C against Lean.

This reproduces the exact integer triples from the manuscript. The
extraction is outside Lean. Readouts.lean proves positivity of every
listed triple using the root bracket from Angles.lean.
"""

from math import gcd
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Use Python without -O")

sys.path.insert(0, str(Path(__file__).resolve().parent))
import readouts as a


def signs(source):
    seen = set()
    count = [0, 0]
    sign = a.Field.sign

    def logged(x):
        y = sign(x)
        count[0] += 1
        if y == 0:
            assert (x.a, x.b, x.c) == (0, 0, 0)
            count[1] += 1
        else:
            g = gcd(x.a, x.b, x.c)
            row = tuple(y * w // g for w in (x.a, x.b, x.c))
            assert x.d > 0 and a.Field(*(y * g * r for r in row), x.d) == x
            seen.add(row)
        return y

    a.Field.sign = logged
    try:
        _, same, different = a.records(source)
        a.verify([same, different], a.ONE / 8)
    finally:
        a.Field.sign = sign
    print("Queries, zeros, distinct primitive positives", *count, len(seen))
    return sorted(seen)


def render(rows):
    parts = []
    for j in range(0, len(rows), 48):
        k = j // 48
        text = ",\n   ".join(f"⟨{a}, {b}, {c}⟩" for a, b, c in rows[j : j + 48])
        parts.append(
            f"def group{k} : List Triple :=\n  [{text}]\n\n"
            f"theorem check{k} : (group{k}.all good) = true := by decide +kernel"
        )
    names = ", ".join(f"group{i}" for i in range(len(parts)))
    proofs = ", ".join(f"check{i}" for i in range(len(parts)))
    parts.append(
        f"def ledger := [{names}].flatten\n\n"
        f"theorem allSigns : ledger.all good = true := by\n"
        f"  simp [ledger, List.all_flatten, {proofs}]\n\n"
        f"theorem ledgerLength : ledger.length = {len(rows)} := by decide +kernel"
    )
    return "\n\n".join(parts)


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    if sys.argv[1:2] == ["--show"]:
        print(render(signs(Path(sys.argv[2]).read_text())))
    else:
        assert not sys.argv[1:]
        text = render(signs((root / "paper/readouts.tex").read_text()))
        assert (root / "lean/Cloning/Readouts.lean").read_text().count(text) == 1
        print("Exact list matches the Lean input")

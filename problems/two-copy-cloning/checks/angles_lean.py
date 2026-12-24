"""Rebuild the list of distinct cubic signs used in the two price verifiers.

Run from the checks directory. Python 3.11 or later. The Lean module
also checks the isolating interval and the sign test for its entries.
"""
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Use Python without -O")

sys.path.insert(0, str(Path(__file__).resolve().parent))
import angles as a
import angles_designated as d


def signs():
    seen = set()
    count = [0, 0]
    sign = a.Cubic.sign

    def logged(x):
        y = sign(x)
        count[0] += 1
        if y == 0:
            assert x.c == (0, 0, 0)
            count[1] += 1
        else:
            n = lcm(*(h.denominator for h in x.c))
            row = [int(y*n*h) for h in x.c]
            f = gcd(*row)
            triple = tuple(r//f for r in row)
            assert all(Fraction(h*f, n) == y*g for h, g in zip(triple, x.c))
            seen.add(triple)
        return y

    a.Cubic.sign = logged
    try:
        a.local()
        a.arc()
        a.endpoints()
        a.mixed()
        for cross in (False, True):
            tab = d.prices(cross)
            d.local(tab, cross)
            d.endpoints(tab, cross)
            d.mixed(tab)
    finally:
        a.Cubic.sign = sign
    print("Queries, zeros, distinct primitive positives", *count, len(seen))
    return sorted(seen)


def render(rows):
    parts = []
    for j in range(0, len(rows), 48):
        k = j//48
        text = ",\n   ".join(f"⟨{a}, {b}, {c}⟩" for a, b, c in rows[j:j+48])
        parts.append(f"def group{k} : List Triple :=\n  [{text}]\n\n"
                     f"theorem check{k} : (group{k}.all good) = true := by decide +kernel")
    names = ", ".join(f"group{i}" for i in range(len(parts)))
    proofs = ", ".join(f"check{i}" for i in range(len(parts)))
    parts.append(f"def ledger := [{names}].flatten\n\n"
                 f"theorem allSigns : ledger.all good = true := by\n"
                 f"  simp [ledger, List.all_flatten, {proofs}]\n\n"
                 f"theorem ledgerLength : ledger.length = {len(rows)} := by decide +kernel")
    return "\n\n".join(parts)


if __name__ == "__main__":
    text = render(signs())
    if sys.argv[1:] == ["--show"]:
        print(text)
    else:
        assert not sys.argv[1:]
        path = Path(__file__).resolve().parents[1]/"lean/Cloning/Angles.lean"
        assert path.read_text().count(text) == 1
        print("Exact list matches the Lean input")

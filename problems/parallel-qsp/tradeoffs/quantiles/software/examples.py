"""Verify actual allocations and norms in the table and the two graphics."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
import json
from math import prod
from pathlib import Path

from assign import check, partition, split

HERE = Path(__file__).resolve().parents[1]
ROOT = HERE.parent if HERE.name == "anc" else HERE
CASE = HERE / "cases" / "cuts.json"
ROWS = (("uniform", 64, 2), ("uniform", 512, 2), ("uniform", 2048, 2),
        ("uniform", 1027, 3), ("uniform", 2053, 5),
        ("cubic", 256, 3), ("cubic", 1027, 3), ("cubic", 2053, 5))


def roots(law, n):
    sites = list(range(1 - n, n, 2))
    if law == "uniform":
        return sites, n
    check(law == "cubic", "unrecognized root law")
    return [u * (n * n + u * u) for u in sites], 2 * n**3


def norm(row, scale):
    """Certify the larger endpoint product on the particular lists in this study."""
    best = max(prod(scale - t for t in row), prod(scale + t for t in row))
    stack = [(-scale, scale)]
    nodes = 0
    while stack:
        a, b = stack.pop()
        nodes += 1
        if prod(max(t - a, b - t) for t in row) <= best:
            continue
        check(b - a > 1 and nodes < 20000, "endpoint norm not certified")
        m = (a + b) // 2
        check(prod(abs(t - m) for t in row) <= best, "larger interior value")
        stack.extend(((a, m), (m, b)))
    return best, nodes


def decimal(q, places=6):
    scale = 10**places
    value = (2 * q.numerator * scale + q.denominator) // (2 * q.denominator)
    a, b = divmod(abs(value), scale)
    return ("-" if value < 0 else "") + f"{a}.{b:0{places}d}"


def fingerprint(rows):
    return sha256(json.dumps(rows, separators=(",", ":")).encode()).hexdigest()


def instance(law, n, k):
    row, scale = roots(law, n)
    baseline, nodes = norm(row, scale)
    entry = {"law": law, "n": n, "k": k, "scale": scale}
    for flag, key in ((False, "ordered"), (True, "balanced")):
        parts, stats = partition(row, scale, k, balance=flag)
        values = [norm(part, scale) for part in parts]
        nodes += sum(v[1] for v in values)
        ratio = F(prod(v[0] for v in values), baseline)
        check(ratio >= 1, "norm ratio")
        entry[key] = {"ratio": decimal(ratio), "assignment": fingerprint(parts),
                      "numerator": sha256(format(ratio.numerator, "x").encode()).hexdigest(),
                      "denominator": sha256(format(ratio.denominator, "x").encode()).hexdigest(),
                      **stats}
    entry["certificate_nodes"] = nodes
    return entry


def table(entries):
    lines = [r"\begin{tabular}{l r r r r r r}", r"\toprule",
             r"List & $n$ & $k$ & Cells & Swaps & Ordered & Adjusted \\", r"\midrule"]
    for row in entries:
        if row["law"] == "cubic" and row["n"] == 256:
            lines.append(r"\midrule")
        a = row["balanced"]
        lines.append(" & ".join(map(str, (row["law"].capitalize(), row["n"],
            row["k"], a["cells"], a["swaps"], row["ordered"]["ratio"],
            a["ratio"]))) + r" \\")
    return "\n".join([*lines, r"\bottomrule", r"\end{tabular}"]) + "\n"


def trace():
    row, scale = roots("uniform", 64)
    record = {"cells": 0, "swaps": 0, "depth": 0, "trace": []}
    selected, rest = split(row, scale, 32, stats=record)
    initial = row[1::2]
    changes = []
    for cell in record["trace"]:
        i, j, a, b, den, first, after, total = cell
        local = row[i:j]
        add = sorted((set(selected) - set(initial)) & set(local))
        drop = sorted((set(initial) - set(selected)) & set(local))
        check(len(add) == len(drop) <= 1, "displayed swaps")
        if add:
            changes.append([add[0], drop[0]])
    record["changes"] = changes
    record["selected"] = selected
    record["complement"] = rest
    outline = []
    for pieces, name in ((initial, "uncorrected"), (selected, "corrected")):
        color = Counter(pieces)
        state = start = 0
        coords = []
        for u, v in zip([-scale, *row], [*row, scale]):
            state += 2 * color[u] - int(u in row)
            coords.append((u, start))
            start += (v - u) * state
        coords.append((scale, start))
        record[name] = coords
        outline.append(r"\def" + chr(92) + name + "coords{")
        for j in range(0, len(coords), 5):
            outline.append(" ".join(f"({x},{y})" for x, y in coords[j:j+5]))
        outline.append("}")
    outline.append(r"\def\selectedroots{" + ",".join(map(str, selected)) + "}")
    outline.append(r"\def\otherroots{" + ",".join(map(str, rest)) + "}")
    return record, "\n".join(outline) + "\n"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate records")
    write = parser.parse_args().write
    entries = []
    for case in ROWS:
        r = instance(*case)
        print(*case, r["ordered"]["ratio"], r["balanced"]["ratio"],
              r["certificate_nodes"], flush=True)
        entries.append(r)
    details, picture = trace()
    print("degree 64 exchanges", details["changes"])
    record = {"cases": entries, "trace": details}
    outputs = {CASE: json.dumps(record, indent=2) + "\n",
               ROOT / "table.tex": table(entries), ROOT / "trace.tex": picture}
    for file, data in outputs.items():
        if write:
            file.write_text(data, encoding="utf-8")
        check(file.read_bytes() == data.encode(), f"record mismatch in {file.name}")


if __name__ == "__main__":
    main()

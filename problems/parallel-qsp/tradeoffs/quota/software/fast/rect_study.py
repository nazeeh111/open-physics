"""Regenerate or audit the two-dimensional quota certificates."""

from argparse import ArgumentParser
from csv import DictWriter
from fractions import Fraction as F
from io import StringIO
from pathlib import Path

from rect_check import decimal, read, verify
from rect_math import need
from rect_reference import reference

HERE = Path(__file__).resolve().parent
CASES = (
    "mixed-flat",
    "odd-flat",
    "interior-flat",
    "odd-gap",
    "interior-gap",
    "notch",
    "window",
    "cross",
    "heat-7-28",
    "three-site",
)
BITS = 36


def write_once(path, blob):
    if not path.exists():
        with path.open("xb") as stream:
            stream.write(blob)
    need(path.read_bytes() == blob, "different file: " + str(path))


def check(root, generate=False):
    if generate:
        from rect_search import run

        root.mkdir(exist_ok=True)
    rows = []
    for name in CASES:
        source = HERE / "cases" / (name + ".json")
        doc = read(source)
        path = root / (name + ".proof.json")
        if generate:
            run(source, path, BITS, 5000, path.exists())
        proof = read(path)
        result = verify(doc, proof)
        need(result["complete"] and result["bits"] == BITS, "incomplete " + name)
        other = reference(doc, 48)
        need(result["lower"] <= other["upper"], "quota exceeds the optimum")
        if "flat" in name:
            need(result["upper"] == 1 and other["lower"] > 1, "flat example")
        if "gap" in name or name == "notch":
            need(1 < result["lower"] <= result["upper"] < other["lower"], "gap example")
        if name == "cross":
            need(other["upper"] == 1 and result["upper"] == 1, "common peak example")
        if name == "window":
            need(result["lower"] <= F(27, 4) <= result["upper"], "known window optimum")
        if name == "heat-7-28":
            need(
                result["lower"] == result["upper"] and other["lower"] <= result["upper"],
                "exact heat price",
            )
        if name == "three-site":
            ratio = F(49, 48)
            power = ratio**96
            expected = []
            for w, count in ((-1, 1), (0, 93), (1, 2)):
                v = ratio ** (96 * w - 1)
                expected.append([str((v - 1) / (v + 1)), 0, count])
            need(1 < power <= 8 and doc["types"] == expected, "three-site family")
            need(
                result["upper"] == 1 and other["lower"] == other["upper"] == power,
                "three-site exact cost",
            )
        keys = {
            "case": name,
            "n": sum(v[2] for v in doc["types"]),
            "status": result["decision"],
            "intervals": result["intervals"],
            "squares": result["squares"],
            "Lambda_lo": decimal(result["lower"], False, 12),
            "Lambda_hi": decimal(result["upper"], True, 12),
            "K_lo": decimal(other["lower"], False, 12),
            "K_hi": decimal(other["upper"], True, 12),
            "allocations": other["rows"],
            "contenders": len(other["possible"]),
            "bytes": path.stat().st_size,
        }
        rows.append(keys)
        print(
            name,
            keys["Lambda_lo"],
            keys["Lambda_hi"],
            keys["K_lo"],
            keys["K_hi"],
            result["squares"],
            flush=True,
        )
    target = StringIO()
    w = DictWriter(target, fieldnames=list(rows[0]), lineterminator="\n")
    w.writeheader()
    w.writerows(rows)
    out = root / "results.csv"
    data = target.getvalue().encode()
    if generate:
        write_once(out, data)
    need(out.read_bytes() == data, "summary table differs")
    print("Rechecked quota and unrestricted allocation bounds on all ten inputs.")


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--make", type=Path)
    ap.add_argument("--root", type=Path, default=HERE / "cases")
    a = ap.parse_args()
    check(a.make or a.root, a.make is not None)

"""Write one checked comparison as native inputs and certificates."""

from argparse import ArgumentParser
from pathlib import Path

from shared import HERE, cases, factor, lc

# isort: split
from audit_lifts import check


def export(name, folder):
    for case in cases():
        if case[0] != name:
            continue
        _, doc, bits, _, source = case
        raw = lc.read(HERE / "records" / f"{name}.json")
        summary = check(*case, raw)
        n = sum(count for _, _, count in doc["types"])
        files = {
            "inventory": {"k": 2, "q": (n + 1) // 2, "quadratics": doc["types"]},
            "sites": doc,
            **raw,
        }
        if source:
            files["lift"] = lc.read(source.with_suffix(".proof.json"))
        folder.mkdir()
        for label, content in files.items():
            path = folder / (label + ".json")
            with path.open("x", encoding="utf-8") as target:
                target.write(factor.encode(content) + "\n")
            if lc.read(path) != content:
                raise ValueError("native proof changed in export")
        print(name, "bits", bits, "comparison", summary["comparison"])
        return
    raise ValueError("unknown case")


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("case", help="name in results.csv")
    ap.add_argument("folder", type=Path, help="new directory")
    args = ap.parse_args()
    export(args.case, args.folder)

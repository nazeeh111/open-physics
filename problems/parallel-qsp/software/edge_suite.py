"""Deterministic examples. Regenerate with --build or verify against the named inputs."""

import json
from argparse import ArgumentParser
from collections import Counter
from csv import DictWriter
from io import StringIO
from pathlib import Path

from edge_check import require
from edge_split import run, write_new


def item(d, rows):
    return {"den": d, "slopes": [list(row) for row in rows]}


def one(q):
    d = 16 * q
    return item(d, [(d, q - 1), (d + q, 1), (-d - 1, q)])


def cloud(q, unit):
    b = 80 * q
    if unit:
        u = [b + 4 * i for i in range(q)]
        v = [-a - (-1) ** i for i, a in enumerate(u)]
        return item(b - 1, Counter(u + v).items())
    u = [2 * q * (b + 3 * i) + 1 for i in range(q)]
    v = [2 - a - (2 * q if i == 0 else 0) for i, a in enumerate(u)]
    return item(2 * q * b, Counter(u + v).items())


def lattice(q, seed):
    # Unsymmetric integer lattices. The second side has exactly the same total.
    def value(top):
        nonlocal seed
        seed = (48271 * seed) % 2147483647
        return seed % top

    u = [1024 + value(65) for _ in range(q)]
    v = list(u)
    for _ in range(q * 6):
        left, right, shift = value(q), value(q), 1 + value(9)
        if v[left] + shift <= 1088 and v[right] - shift >= 1024:
            v[left] += shift
            v[right] -= shift
    return item(1024, sorted(Counter(u + [-x for x in v]).items()))


def perturbed():
    spec = lattice(4, 11)
    require(
        [r[0] for r in spec["slopes"]]
        == [-1086, -1080, -1060, -1053, 1038, 1068, 1085, 1088],
        "base",
    )
    for i, r in enumerate(spec["slopes"]):
        r[0] = r[0] * 4096 + (1 if i == 2 else -1 if i == 1 else 0)
    spec["den"] *= 4096
    return spec


def examples():
    yield "perturbed", perturbed()
    for q in (2, 4, 16, 64, 256, 1024, 8192, 1 << 80):
        yield f"one-{q}", one(q)
    for q in (4, 16, 64, 256, 1024, 4096):
        for u in (False, True):
            yield ("unit-" if u else "residue-") + str(q), cloud(q, u)
    for q in (2, 4, 6, 8, 16, 32, 64):
        for s in (11, 31):
            yield f"lattice-{q}-{s}", lattice(q, s)


def record(path, data, build):
    if build and not path.exists():
        write_new(path, data)
    require(path.is_file(), f"missing {path.name}")
    require(path.read_bytes() == data, f"unexpected file {path.name}")


def suite(folder, build=False):
    if build:
        folder.mkdir(exist_ok=True, parents=True)
    data = StringIO()
    fields = (
        "case",
        "q",
        "types",
        "rule",
        "slope",
        "exact_choice",
        "peak_states",
        "K_lo",
        "K_hi",
        "trials_lo",
        "trials_hi",
        "serial_hi",
        "gaussian_bias_hi",
    )
    writer = DictWriter(data, list(fields), lineterminator="\n")
    writer.writeheader()
    for name, spec in examples():
        inp, proof = folder / f"{name}.input.json", folder / f"{name}.proof.json"
        record(inp, (json.dumps(spec, separators=(",", ":")) + "\n").encode(), build)
        require(build or proof.is_file(), "missing certificate")
        row = run(inp, proof, name.startswith("lattice"))
        row["case"] = name
        writer.writerow({k: row[k] for k in fields})
        print(
            name,
            row["rule"],
            "exact" if row["exact_choice"] else "slope only",
            row["trials_lo"],
            row["trials_hi"],
            flush=True,
        )
    record(folder / "bounds.csv", data.getvalue().encode(), build)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("folder", type=Path)
    p.add_argument("--build", action="store_true")
    a = p.parse_args()
    suite(a.folder, a.build)

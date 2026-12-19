"""Offline replay of the cubic sign and finite-rule bounds. See README.md."""

import sys
from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
from json import loads
from os import environ
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
FILES = {
    "README.md",
    "branch.py",
    "data.json",
    "identities.py",
    "latitude.py",
    "meridian.cpp",
    "remesh.py",
    "verify.py",
}


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def manifest():
    checked = set()
    for row in (ROOT / "SHA256SUMS").read_text().splitlines():
        digest, name = row.split()
        require(name in FILES and name not in checked, "manifest contents")
        p = ROOT / name
        require(
            not p.is_symlink() and sha256(p.read_bytes()).hexdigest() == digest, name
        )
        checked.add(name)
    require(checked == FILES, "manifest incomplete")
    data = loads((ROOT / "data.json").read_text())
    require(
        data["filter"] == [272 - j * (j + 1) for j in range(16)], "filter coefficients"
    )
    require(
        len(data["Chebyshev"]) == 14 and all(type(v) is int for v in data["Chebyshev"]),
        "polynomial",
    )
    return data


def proof(data, first):
    import identities

    if first:
        import branch as module
    else:
        import latitude as module
    module.branch()
    a, b = map(F, data["w"])
    require(F(".1888") < a < b < F(".1889"), "root domain")
    (t, T), (v, V) = module.root(a, b)
    results = {
        "t": (t, T),
        "V": (v, V),
        "ratio": (1 / V, 1 / v),
        "c": (35 * t / (6 + 21 * t), 35 * T / (6 + 21 * T)),
    }
    for key, (left, right) in results.items():
        l, h = map(F, data[key])
        require(l < left <= right < h, ("enclosure", key))
        print(
            f"{module.__name__} verified {key} in ({data[key][0]}, {data[key][1]})",
            flush=True,
        )
    require(
        F(3, 7) < t < T < F(1, 2) and F(173, 250) < v < V < F(1135, 1600),
        "multiplier comparison",
    )
    identities.scalar(data)
    score, mu = (identities.first if first else identities.second)(data)
    require(mu == F(90, 91), "positive filter")
    require(score > F(".6935"), "degree-three sign test")
    require(
        min(score, mu * v) > F(data["finite_fraction"]) == F(".6921498") > F(173, 250),
        "finite bound",
    )
    print("Finite-rule sign lower bound verified. Zonal score", score, flush=True)
    return score, mu, results


def meridians(first):
    if first:
        if sys.flags.optimize:
            raise RuntimeError("run the verifier without -O")
        with TemporaryDirectory(
            prefix="cubic-check-", ignore_cleanup_errors=True
        ) as tmp:
            exe = Path(tmp) / "meridian"
            run(
                [
                    environ.get("CXX", "c++"),
                    "-std=c++20",
                    "-O3",
                    "-ftrapv",
                    str(ROOT / "meridian.cpp"),
                    "-o",
                    str(exe),
                ],
                check=True,
            )
            run([str(exe)], check=True)
    else:
        import remesh

        remesh.main()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--only", choices=("first", "second", "parameters", "meridians")
    )
    part = parser.parse_args().only
    data = manifest()
    # Allow an isolated invocation, including from the extracted anc directory.
    sys.path.insert(0, str(ROOT))
    results = []
    for first in [True, False]:
        if part == ("second" if first else "first"):
            continue
        if part != "meridians":
            results.append(proof(data, first))
        if part != "parameters":
            meridians(first)
    if len(results) == 2:
        a, b = results
        require(a[:2] == b[:2], "polynomial discrepancy")
        for k, (l, r) in a[2].items():
            L, R = b[2][k]
            require(max(l, L) <= min(r, R), ("disjoint intervals", k))
    if part is None:
        print(
            "Both cubic replays passed. The unrestricted Werner visibility remains undecided."
        )
    else:
        print("Passed selected checks only.", part)


if __name__ == "__main__":
    main()

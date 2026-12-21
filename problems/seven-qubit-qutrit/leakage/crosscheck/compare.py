"""Reconstruct the coefficient fingerprints of the six published inputs.

The default path uses only this directory, a C++17 compiler and the six
integer witnesses. --primary uses the article's Python implementation.
Supply individual names to resume at any certificate.
"""

import argparse
import json
import subprocess
import sys
import tempfile
from fractions import Fraction
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHECK = HERE.parent / "checks"
sys.path.insert(0, str(HERE))


def digest(raw):
    return sha256(raw).hexdigest()


def input_data(name, record):
    raw = (CHECK / (name + ".json")).read_bytes()
    if record["input"] != digest(raw):
        raise ValueError("unrecognized certificate " + name)
    return json.loads(raw)


def compile_pairs(root):
    prog = root / "cosets"
    subprocess.run(
        [
            "clang++",
            "-std=c++17",
            "-O2",
            "-ftrapv",
            "-Wall",
            "-Wextra",
            str(HERE / "cosets.cpp"),
            "-o",
            str(prog),
        ],
        check=True,
    )
    return prog


def direct(name, data, prog):
    from upper import expand

    if name in ("small", "parity4"):
        from physical import lower

        values = lower(0 if name == "small" else 4, data)
        return values, [] if name == "small" else expand("r4", data)
    from encode import encode

    i = int(name[-1])
    txt = "\n".join(" ".join(map(str, row)) for row in encode(i, data)) + "\n"
    raw = subprocess.check_output([str(prog)], input=txt.encode())
    return list(map(int, raw.splitlines())), expand(i, data)


def primary(name, data):
    sys.path.insert(0, str(CHECK))
    import run

    hi = []
    if name in ("small", "parity4"):
        lo = {}
        if name == "small":
            run.small.lower(data, lo.__setitem__)
        else:
            run.single.lower(4, data, lo.__setitem__)
            run.single.upper(4, data, lambda i, v: hi.append(v))
        return lo, hi
    lo = []
    ctx = run.paired.model(int(name[-1]), data)
    run.paired.lower(ctx, data, lambda i, v: lo.append(v))
    run.paired.upper(ctx, data, lambda i, v: hi.append(v))
    return lo, hi


def compare(values, goal):
    if isinstance(values, dict):
        lines = [f"{k} {v}\n" for k, v in sorted(values.items())]
    else:
        lines = [f"{v}\n" for v in values]
    fp = digest("".join(lines).encode())
    if len(lines) != goal["count"] or fp != goal["sha256"]:
        raise ValueError(f"coefficient mismatch, got {len(lines)} entries and {fp}")
    print("  matched", len(lines), fp, flush=True)


def verify(name, data, record, lo, hi):
    compare(lo, record["lower"])
    if "upper" in record:
        compare(hi, record["upper"])
    L = sum(c for _, c in data["neg"])
    physical = isinstance(lo, dict)
    if physical:
        assert min(lo) == "0000000"
        lo = [lo[k] for k in sorted(lo)]
    d = Fraction(-lo[0] - sum(map(abs, lo[1:])), (128 if physical else 1024) * L)
    if name == "small":
        z, j, k = data["cap"]
        assert (j, k) == (10, 9)
        c = Fraction(z, L)
        assert 167 < 10**6 * c < 168 and 10**6 * d > 215
        assert c * (9 - 10 * Fraction(15, 17) ** 2) < d and d + c > Fraction(1, 52**2)
        print("  global lower", d, "multiplier", c, flush=True)
    else:
        u = Fraction(
            hi[0] + sum(v for v in hi[1:] if v > 0), (128 if physical else 32) * L
        )
        m, n = (26, 30) if physical else (62, 77)
        assert n * n * d > 1 and d <= u < (m - 1) ** 2 * d
        print("  lower", d, "upper", u, flush=True)


def main():
    if not __debug__:
        raise RuntimeError("use ordinary Python with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--primary",
        action="store_true",
        help="compare the paper verifier with the same fingerprints",
    )
    parser.add_argument(
        "names", nargs="*", help="small, parity4, pair0, pair1, pair2 or pair4"
    )
    args = parser.parse_args()
    rows = json.loads((HERE / "rows.json").read_bytes())
    names = args.names or list(rows)
    if any(name not in rows for name in names) or len(set(names)) != len(names):
        parser.error("unknown or duplicate certificate")
    with tempfile.TemporaryDirectory() as tmp:
        prog = None
        for name in names:
            print("Checking", name, "primary" if args.primary else "direct", flush=True)
            data = input_data(name, rows[name])
            if not args.primary and name.startswith("pair") and prog is None:
                prog = compile_pairs(Path(tmp))
            lo, hi = primary(name, data) if args.primary else direct(name, data, prog)
            verify(name, data, rows[name], lo, hi)
    print("All coefficients matched for", len(names), "certificates.", flush=True)


if __name__ == "__main__":
    main()

"""Replay the pinned three-line inequality with the direct MPFR source."""
from argparse import ArgumentParser
from contextlib import nullcontext
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import json
import os
import shlex
import subprocess

HERE = Path(__file__).resolve().parent
COMPARE = "472880fbd299d2d7e4fe30ab34f2a678de644678585d6e2ec7bceb906d7e7081"
HEADER = "2afe873e44e4fa4e055b5efa151849700ebc8cc01ed2104b84a0cb1cc35aa07f"
PARAMETERS = "f5fd14171e3ce469e53b3e4bdfaa82d7c364728fb5f410a4442f79e57bb27adb"
MODIFIED = "861831ab177e8bea23c521f04ad740b6888e883d02cd30fe5cefb28e7ca1c903"


def check(data, expected, label):
    if sha256(data).hexdigest() != expected:
        raise RuntimeError("Wrong digest for " + label)
    return data


def rational(text):
    x = Fraction(text)
    if not (0 < x < 1 and x.denominator < 2**53):
        raise ValueError("Expected positive integers exactly representable in binary64")
    return f"I({x.numerator}.)/{x.denominator}."


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--source", type=Path, default=HERE.parent / "osman",
                   help="directory containing the reference compare.cpp and enclosure.hpp")
    p.add_argument("--work", type=Path, help="empty directory in which to retain build outputs")
    p.add_argument("--inputs-only", action="store_true", help="check digests and counts only")
    args = p.parse_args()
    src = args.source
    meta = json.loads(check((HERE/"parameters.json").read_bytes(), PARAMETERS, "parameters"))
    raw = {}
    for name, n, low, high in (("profile", 16618, -2*10**14 + 1, 2*10**14),
                               ("wave", 335, 1-2**52, 2**52), ("lift", 131073, 0, 2**52)):
        data = gzip.decompress((HERE/(name+".txt.gz")).read_bytes())
        raw[name+".txt"] = check(data, meta["sha256"][name], name)
        v = [int(z) for z in data.split()]
        if len(v) != n or min(v) < low or max(v) >= high:
            raise RuntimeError("Invalid data in " + name)
    cpp = check((src/"compare.cpp").read_bytes(), COMPARE, "reference checker").decode()
    raw["enclosure.hpp"] = check((src/"enclosure.hpp").read_bytes(), HEADER, "interval header")
    # Retain all bounds and the original strict margin requirement.
    q, s = meta["q"], meta["s"]
    for old, new in [("I(4)*221448135/3000000000.", f"I(4)*({rational(q)})/3"),
                     ("I(885275)/1e8", rational(s))]:
        if cpp.count(old) != 1:
            raise RuntimeError("Source mismatch at " + old)
        cpp = cpp.replace(old, new)
    raw["compare.cpp"] = check(cpp.encode(), MODIFIED, "checker with new parameters")
    print("Receiver Pauli error", q, "exponent", s, flush=True)
    print("Generated source SHA256", MODIFIED, flush=True)
    if args.inputs_only:
        print("Inputs only. No numerical comparison performed.")
        return

    if args.work is not None:
        args.work.mkdir(exist_ok=True)
        if any(args.work.iterdir()):
            raise RuntimeError("Build directory is not empty")
    manager = nullcontext(args.work) if args.work is not None else TemporaryDirectory()
    with manager as work:
        folder = Path(work).resolve()
        for name, data in raw.items():
            (folder/name).write_bytes(data)
        libs = shlex.split(os.environ.get("MPFR_LIBS", "-lmpfr -lgmp"))
        cmd = [os.environ.get("CXX", "c++"), "-std=c++20", "-O3", "-fno-fast-math",
               "-ffp-contract=off", "compare.cpp", *libs, "-o", "compare"]
        subprocess.run(cmd, cwd=folder, check=True)
        exe = folder / "compare"
        before = sha256(exe.read_bytes()).hexdigest()
        subprocess.run([str(exe), ".", "lift.txt"], cwd=folder, check=True)
        check(exe.read_bytes(), before, "executable after run")
        for name, data in raw.items():
            if (folder/name).read_bytes() != data:
                raise RuntimeError("Changed during comparison " + name)
    print("PASS pinned three-line margin exceeds 4e-8.")


if __name__ == "__main__":
    main()

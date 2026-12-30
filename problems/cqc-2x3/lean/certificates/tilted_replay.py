"""Replay the worked example independently of the large rectangle archive.

Run under lake env after building the ordinary CQC library. This script
uses only the three example files, the pinned Lean and its dependencies.
"""
import argparse
from pathlib import Path
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from cap_replay import ROOT, require, validate_report

MODULES = ["TiltedRecord", "TiltedBases", "AlignedRecord"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="new output directory")
    parser.add_argument("--library", type=Path, default=ROOT/".lake/build/lib/lean/CQC",
                        help="the CQC directory of a matching ordinary Lake build")
    parser.add_argument("--recheck", action="store_true",
                        help="also replay the three compiled modules in a fresh kernel environment")
    args = parser.parse_args()
    out = args.directory.resolve()
    out.mkdir(parents=True, exist_ok=False)
    library = out/"lib/CQC"
    library.mkdir(parents=True)
    # Lean resolves the CQC package as a unit. All ordinary dependencies
    # must be visible alongside the three newly compiled example modules.
    base = args.library.resolve()
    for n in ("ExplicitBits", "CoverGibbs"):
        require((base/(n+".olean")).is_file(), "build the ordinary CQC library first")
    for path in sorted(base.rglob("*.olean")):
        rel = path.relative_to(base)
        if path.stem in MODULES or not (ROOT/"CQC"/rel.with_suffix(".lean")).is_file():
            continue
        target = library/rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.symlink_to(path.resolve(strict=True))
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    env["LEAN_PATH"] = str(library.parent)+os.pathsep+env.get("LEAN_PATH", "")
    command = ["lean", "-j1", "-s131072", "-DwarningAsError=true"]
    require("version 4.19.0," in subprocess.check_output(
        ["lean", "--version"], cwd=ROOT, env=env, text=True), "pinned Lean required")
    subprocess.run([sys.executable, "-IB", str(HERE/"verification_example.py")], check=True)
    expected = (HERE/"tilted-axioms.txt").read_bytes()
    records = []
    for name in MODULES:
        print("Checking", name, flush=True)
        src = HERE/"CQC"/(name+".lean")
        dst = library/(name+".olean")
        result = subprocess.run([*command, "--root="+str(HERE), "-o", str(dst), str(src)],
                                cwd=ROOT, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        (out/(name+".txt")).write_bytes(result.stdout)
        require(result.returncode == 0 and dst.is_file() and dst.stat().st_size > 0,
                "Lean failed, see "+str(out/(name+".txt")))
        validate_report(src, result.stdout.decode())
        records.append(result.stdout)
    require(b"".join(records) == expected, "example reports differ")
    if args.recheck:
        replay = [*command, "--run", str(HERE/"RecheckModules.lean"),
                  *("CQC."+m for m in MODULES)]
        with (out/"recheck.txt").open("x") as log:
            subprocess.run(replay, cwd=ROOT, env=env, check=True, stdout=log,
                           stderr=subprocess.STDOUT)
        require("Passed 3 modules" in (out/"recheck.txt").read_text(), "missing replay")
    print("Accepted the explicit bases, strict example and equality example in bits.")


if __name__ == "__main__":
    main()

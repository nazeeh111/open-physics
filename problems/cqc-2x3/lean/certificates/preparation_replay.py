"""Build the exact range at fixed measurement data in Lean 4.

This proof uses two previously published modules for the standard and
Fourier frames. It has no dependency on the finite rectangle tests.
Use a fresh output path and a matching build of the ordinary imports.
"""
from pathlib import Path
import argparse
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from cap_replay import ROOT, require, validate_report

BASE = ["HiddenClosed", "HiddenSupport", "CoverMatrixPinch", "CoverConditional",
        "FiberRank", "PlaneLaw", "FiberContinuity", "ExplicitBits", "CoverGibbs",
        "EdgeLog", "PlaneCost"]
BASIS = ["TiltedRecord", "TiltedBases"]
CORE = ["TwoSignals", "SignalSigns", "SignalRange", "SignalPinch", "SignalScale",
        "SignalDiscard", "SignalReflect", "SignalSpectrum", "SignalMix", "SignalSpin",
        "SignalTags", "SignalModel", "SignalFamily", "SignalShift", "SignalSlope", "SignalDet",
        "SignalBlocks", "SignalCoefficients"]
FINAL = ["SignalTables", "SignalResult", "SignalFiber", "SignalExample", "SignalWeight",
         "SignalMixed", "SignalNumbers", "SignalPrecision", "SignalRanks", "SignalPair"]


def proof(name):
    return (ROOT if name in CORE else HERE)/"CQC"/(name+".lean")


def reports():
    """Bind each saved report to its own declarations, in dependency order."""
    known = (HERE/"tilted-axioms.txt").read_bytes().splitlines(keepends=True)
    new = (HERE/"preparation-axioms.txt").read_bytes().splitlines(keepends=True)
    require(len(set(new)) == len(new) == 149, "expected 149 distinct reports")
    selected = {}
    for names, rows in [(BASIS+["AlignedRecord"], known), (CORE+FINAL, new)]:
        offset = 0
        for name in names:
            src = proof(name)
            count = len(re.findall(r"^#print axioms (\S+)$", src.read_text(), re.M))
            require(count > 0, "missing report declarations in "+src.name)
            section = b"".join(rows[offset:offset+count])
            validate_report(src, section.decode())
            selected[name] = section
            offset += count
        require(len(rows) == offset, "unexpected report lines")
    validate_report(HERE/"PreparationAudit.lean", b"".join(new).decode())
    return selected


def build(out, base, recheck):
    expected = reports()
    order = BASIS+CORE+FINAL
    for name in BASE:
        require((base/(name+".olean")).is_file(), "first build CQC."+name)
    out.mkdir(parents=True, exist_ok=False)
    library = out/"lib/CQC"
    library.mkdir(parents=True)
    # Existing certificate objects, including previous copies of the targets,
    # must never supply one of the requested proofs.
    for path in sorted(base.rglob("*.olean")):
        rel = path.relative_to(base)
        if path.stem in order or not (ROOT/"CQC"/rel.with_suffix(".lean")).is_file():
            continue
        target = library/rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.symlink_to(path.resolve(strict=True))
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    env["LEAN_PATH"] = str(library.parent)+os.pathsep+env.get("LEAN_PATH", "")
    command = ["lean", "-j1", "-s131072", "-DwarningAsError=true"]
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, env=env, text=True)
    require("version 4.19.0," in version, "use the pinned version of Lean")
    print(version.rstrip(), flush=True)

    def run(label, options):
        log = out/(label+".txt")
        with log.open("xb") as stream:
            result = subprocess.run([*command, *options], env=env, cwd=ROOT, stdout=stream,
                                    stderr=subprocess.STDOUT)
        require(result.returncode == 0, "Lean failed, see "+str(log))
        return log.read_bytes()

    for name in order:
        src = proof(name)
        obj = library/(name+".olean")
        print("Checking", name, flush=True)
        transcript = run(name, ["-DElab.async=false", "--root="+str(src.parents[1]),
                                "-o", str(obj), str(src)])
        require(obj.is_file() and not obj.is_symlink() and obj.stat().st_size, name)
        validate_report(src, transcript.decode())
        require(transcript == expected[name], "changed report for "+name)
    audit = HERE/"PreparationAudit.lean"
    result = run("audit", ["-DElab.async=false", "--root="+str(HERE), str(audit)])
    validate_report(audit, result.decode())
    require(result == (HERE/"preparation-axioms.txt").read_bytes(), "joint reports differ")
    if recheck:
        replay = run("recheck", ["--run", str(HERE/"RecheckModules.lean"),
                                 *("CQC."+n for n in order)]).decode()
        require("Passed 30 modules" in replay, "incomplete fresh kernel replay")
        print(replay.splitlines()[-1], flush=True)
        plain = run("proofs", ["--run", str(HERE/"RecheckModules.lean"),
                               *("CQC."+n for n in CORE+FINAL)]).decode()
        require(re.search(r"Passed 28 modules with \d+ replayed, \d+ repeated and 0 excluded declarations\.",
                          plain), "incomplete or non-kernel declarations in the new modules")
        print(plain.splitlines()[-1], flush=True)
    print("Accepted 28 new modules and two basis modules. All 149 new reports agree.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="fresh output directory")
    parser.add_argument("--library", type=Path, default=ROOT/".lake/build/lib/lean/CQC",
                        help="CQC directory for the ordinary dependencies")
    parser.add_argument("--recheck", action="store_true", help="replay in a fresh kernel")
    args = parser.parse_args()
    build(args.directory.resolve(), args.library.resolve(), args.recheck)


if __name__ == "__main__":
    main()

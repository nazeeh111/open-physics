"""Recompile the local channel consumer against a pinned Goel dependency graph."""
import argparse
import os
from pathlib import Path
import re
import subprocess

import verify

HERE = Path(__file__).resolve().parent
RAIL = HERE.parents[1] / "lean" / "QubitCapacity" / "Rail.lean"
UPSTREAM = {
    'DepolarizingCriterion.quadratic_criterion',
    'DepolarizingCriterion.depolarizing_capacity_pos',
    'DepolarizingCriterion.quantumCapacity_eq_zero_of_isAntidegradable',
}


def rail_port():
    """Only the renamed sqrt module and simp-list updates differ across toolchains."""
    lines = RAIL.read_text().splitlines(keepends=True)
    for i, line in enumerate(lines):
        line = line.replace("Mathlib.Data.Real.Sqrt", "Mathlib.Analysis.Real.Sqrt")
        if i+1 in {114, 122, 145, 193, 341, 351, 371}:
            verify.require(", Fintype.sum_bool" in line, "unexpected Bool simp list")
            line = line.replace(", Fintype.sum_bool", "")
        lines[i] = line.replace("if_true", "ite_true")
    return "".join(lines)


def six_port():
    """Port the same local matrix proof, removing redundant tactics on 4.35."""
    lines = RAIL.with_name("Six.lean").read_text().splitlines(keepends=True)
    for i, line in enumerate(lines):
        line = line.replace("Mathlib.Data.Real.Sqrt", "Mathlib.Analysis.Real.Sqrt")
        if i + 1 in {141, 149}:
            verify.require(", Fintype.sum_bool" in line, "unexpected erasure simp list")
            line = line.replace(", Fintype.sum_bool", "")
        if i + 1 == 256:
            verify.require("field_simp; ring" in line, "unexpected scaling tactic")
            line = line.replace("field_simp; ring", "field_simp")
        lines[i] = line
    return "".join(lines)


def check(work):
    sources = {"Rail": rail_port(), "Six": six_port()}
    for mod in ("Operational", "Joint", "Lift", "Packed", "Routes", "AllDepolarizing",
                "Clone", "TensorAD", "Threshold"):
        sources[mod] = (HERE / (mod + ".lean")).read_text()
    wanted = set(UPSTREAM)
    for name, src in sources.items():
        path = work/(name+".lean")
        path.write_text(src)
        print("Checking", name, flush=True)
        output = verify.run(work, "lean", "-j2", "-DautoImplicit=false",
                            "-DrelaxedAutoImplicit=false", "-DwarningAsError=true",
                            "-o", name+".olean", name+".lean")
        local = set(re.findall(r"^#print axioms (\S+)$", src, re.M))
        verify.reports(output, local)
        wanted.update(local)
    verify.require(len(wanted) == 36, "missing a bridge declaration")
    test = "import Threshold\n" + "".join(
        "#print axioms " + s + "\n" for s in sorted(wanted))
    proof = verify.run(work, "lean", "-j2", "-DwarningAsError=true", "--stdin", source=test)
    report = verify.reports(proof, wanted)
    for name, deps in sorted(report.items()):
        print(name + "\t" + ", ".join(deps))
    print("Axiom audit passed for", len(report), "declarations.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("checkout", type=Path)
    p.add_argument("scratch", type=Path)
    p.add_argument("--focused", action="store_true",
                   help="use a successful focused.py compilation in scratch")
    args = p.parse_args()
    root = args.checkout.resolve(strict=True)/"lean"
    work = args.scratch.resolve()
    verify.require(not work.is_relative_to(root), "place scratch outside the upstream checkout")
    work.mkdir(parents=True, exist_ok=True)
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    verify.test_parser()
    verify.audit_pin(root)
    if args.focused:
        import focused
        focused.main([str(root.parent), str(work), "--skip-build", "--modules-only"])
    else:
        verify.require(not (work/"DepolarizingCriterion").exists(),
                       "use a fresh scratch directory for the literal imports")
        subprocess.run(["lake", "--no-cache", "build",
                        "+DepolarizingCriterion.Capacity.Examples"], cwd=root, check=True)
        paths = verify.run(root, "lake", "--no-cache", "env", "printenv", "LEAN_PATH")
        os.environ["LEAN_PATH"] = os.pathsep.join([str(work)]+[
            str((root/s).resolve()) for s in paths.strip().split(os.pathsep)])
    verify.require(verify.TOOLCHAIN in verify.run(work, "lean", "--version"), "wrong Lean")
    check(work)
    verify.audit_pin(root)


if __name__ == "__main__":
    main()

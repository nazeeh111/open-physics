"""Rebuild the proof from source using Lean 4.19 and ordinary Mathlib."""
import argparse
import hashlib
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
MODULES = ("Assignment", "Profile", "Slack", "Endpoints", "Sorting", "Calibration",
           "Consequences", "Acceptance")
TRUSTED = {"propext", "Classical.choice", "Quot.sound"}
PIN = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
BAD = re.compile(r"\b(sorryAx|unsafe|axiom|admit|sorry|native_decide|run_tac|run_cmd)\b")
DECL = re.compile(r"^(def|theorem|structure) (\w+(?:\.\w+)*)\b", re.M)


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def run(cmd, cwd, env, reject=False):
    result = subprocess.run(cmd, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, check=False)
    out = result.stdout
    if reject:
        require(result.returncode != 0 and "type mismatch" in out and
                "check_order" in out and "31" in out and "30" in out, out)
    else:
        require(result.returncode == 0 and not re.search(r"\b(warning|error):", out),
                out or f"{cmd[0]} exited {result.returncode}")
    return out.strip()


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="Lake folder with pinned Mathlib")
    parser.add_argument("--ambient", action="store_true",
                        help="use the supplied PATH and LEAN_PATH instead of lake env")
    parser.add_argument("--listing", action="store_true", help="print all dependencies")
    args = parser.parse_args()
    project = args.project.resolve()
    packages = json.loads((project/"lake-manifest.json").read_text())["packages"]
    require(any(p["name"] == "mathlib" and p["rev"] == PIN for p in packages),
            "Incorrect Mathlib revision")
    require((project/"lean-toolchain").read_text().strip() == "leanprover/lean4:v4.19.0",
            "Expected pinned Lean 4.19.0")
    env = os.environ.copy()
    if not args.ambient:
        for key in ["LEAN_PATH", "PATH"]:
            values = run(["lake", "env", "printenv", key], project, os.environ)
            env[key] = os.pathsep.join(str((project/p).resolve()) for p in
                                      values.split(os.pathsep) if p)
    version = run(["lean", "--version"], project, env)
    require("version 4.19.0," in version, "Expected Lean 4.19.0")
    print(version)
    print("Mathlib", PIN)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        env["LEAN_PATH"] = os.pathsep.join((str(work), env["LEAN_PATH"]))
        names, past, hashes = [], set(), {}
        count = 0
        for mod in MODULES:
            path = ROOT/(mod + ".lean")
            source = path.read_text()
            require(not BAD.search(source), "Forbidden command in " + mod)
            for dep in re.findall(r"^import (\S+)", source, re.M):
                require(dep in past or dep.startswith("Mathlib."), "Unexpected import " + dep)
            hashes[path] = digest(path)
            (work/path.name).write_text(source)
            require(digest(work/path.name) == hashes[path], "Copy changed")
            matches = DECL.findall(source)
            count += sum(kind == "theorem" for kind, _ in matches)
            names.extend("Ordinary."+name for _, name in matches)
            cmd = ["lean", "-j1", "-DwarningAsError=true"]
            run(cmd + ["-o", mod+".olean", path.name], work, env)
            require((work/(mod+".olean")).is_file(), "Missing build for "+mod)
            print(hashes[path], mod+".lean", len(matches), "declarations", flush=True)
            past.add(mod)
        require(len(set(names)) == len(names) and len(names)>85, "Declaration inventory")
        inventory = "import Acceptance\n" + "".join("#print axioms "+x+"\n" for x in names)
        (work/"Inventory.lean").write_text(inventory)
        out = run(cmd + ["Inventory.lean"], work, env)
        reports = re.findall(r"'(Ordinary\.[\w.]+)' (?:(?:depends on axioms: \[([^\]]*)\])|"
                             r"(?:does not depend on any axioms))", out)
        require([n for n, _ in reports] == names, out)
        seen = set()
        for name, deps in reports:
            used = {s.strip() for s in deps.split(",") if s.strip()}
            require(used <= TRUSTED, f"Unexpected dependencies of {name} {used}")
            seen.update(used)
        if args.listing:
            print(out)
        print(len(names), "declarations including", count, "theorems")
        print("Axiom union", ", ".join(sorted(seen)))
        source = (ROOT/"Acceptance.lean").read_text()
        prefix = source.split("theorem check_order :", 1)[1].split("30 := by", 1)[0]
        check = ("import Acceptance\nopen Ordinary\nexample :" + prefix +
                 "31 :=\n  Ordinary.check_order\n")
        (work/"Negative.lean").write_text(check)
        run(cmd + ["Negative.lean"], work, env, reject=True)
        print("Changing the minimum from 30 to 31 was rejected")
        require(all(digest(p)==h for p,h in hashes.items()), "Sources changed during replay")


if __name__ == "__main__":
    main()

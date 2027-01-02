"""Recheck the endpoint decay and aligned profiles in Lean 4.19.0."""

from collections import Counter
from contextlib import contextmanager
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
UNITS = ('Envelope', 'Scalar', 'Profiles', 'Vertices', 'Drops', 'Aligned', 'Attainment', 'Votes', 'Transfer', 'Chord', 'Pressure', 'Distances', 'Markers', 'Acceptance', 'Witnesses', 'MomentRounding', 'LogBudget', 'SmallLoss', 'Reserves', 'Packet', 'FixedCap', 'PacketChecks', 'AxiomChecks')
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}
HEAD = re.compile(r"^(?:theorem|def) ([A-Za-z0-9_]+)\b")
PRINT = re.compile(r"^#print axioms (\S+)$", re.MULTILINE)
REPORT = re.compile(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)")
NEGATIVE = """import Witnesses
example : Alignment.E 5 (3/2) = 4/5 :=
  Alignment.Tests.upper_grid
"""
LOGIC = "6caaee842e9495688c1567e78c0e68dbb96942aa"
MATHLIB = "c44e0c8ee63ca166450922a373c7409c5d26b00b"


def require(ok, why):
    if not ok:
        raise ValueError(why)


def source_bytes(path):
    data = (HERE / path).read_bytes()
    print(sha256(data).hexdigest(), path, flush=True)
    return data


def inventory(text):
    """Collect all explicit mathematical declarations in this source layout."""
    forbidden = r"\b(sorry|admit|axiom|sorryAx|unsafe|partial|opaque|native_decide|extern|implemented_by)\b"
    require(re.search(forbidden, text) is None, "Unexpected declaration or placeholder")
    require("set_option" not in text, "Do not change checker options in sources")
    parts, names = [], []
    for line in text.splitlines():
        if line.startswith("namespace "):
            parts.append(line.split()[1])
        elif line.startswith("end "):
            require(parts and parts.pop() == line.split()[1], "Namespace mismatch")
        elif (m := HEAD.match(line)):
            names.append(".".join(parts + [m.group(1)]))
        elif re.search(r"^\s*(?:@\[[^]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)?"
                       r"(?:def|lemma|theorem|abbrev|class|inductive|structure|instance|example)\s", line):
            raise ValueError("Untracked declaration " + line)
    require(not parts, "Missing namespace terminator")
    return names


def verify_dependencies(names, checks, text, expected):
    requests = PRINT.findall(checks)
    require(len(names) == len(set(names)) == 264, "Unexpected declaration count")
    require(Counter(names) == Counter(requests), "Missing or repeated dependency query")
    reports = REPORT.findall(text)
    require(Counter(names) == Counter(n for n, _ in reports), "Missing or repeated kernel report")
    actual = {}
    for name, raw in reports:
        deps = {item.strip() for item in raw.split(",") if item.strip()}
        require(deps <= ALLOWED, f"{name} uses unexpected axioms {deps - ALLOWED}")
        actual[name] = sorted(deps)
    require(actual == expected, "Dependency report differs from dependencies.json")
    print(f"All {len(names)} exact dependency sets match", flush=True)
    for a in sorted(ALLOWED):
        print(a, sum(a in items for items in actual.values()), flush=True)


@contextmanager
def scratch():
    # Keep scratch files beside the proof so an audit needs no external write access.
    tmp = Path(tempfile.mkdtemp(prefix=".alignment-audit-", dir=HERE))
    try:
        yield tmp
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
        if tmp.exists():
            if any(p.is_file() for p in tmp.rglob("*")):
                raise OSError("Could not remove temporary files under " + str(tmp))
            print("Only an empty temporary directory remains.", file=sys.stderr)


def check_unit(name, root, env, reject=False):
    cmd = ["lean", "-j", "1", "-DwarningAsError=true"]
    if not reject:
        cmd += ["-o", name + ".olean"]
    cmd.append(name + ".lean")
    proc = subprocess.run(cmd, cwd=root, env=env, text=True, encoding="utf-8",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    text = proc.stdout
    if reject:
        print(text, end="", flush=True)
        require(proc.returncode != 0 and "type mismatch" in text and
                "Alignment.Tests.upper_grid" in text and "4 / 5" in text and "9 / 10" in text,
                "Expected rejection of the altered width-five value")
        print("Incorrect value 4/5 rejected", flush=True)
    else:
        require(proc.returncode == 0 and "warning:" not in text.lower(), text)
        print(name, "verified", flush=True)
    return text


def main():
    lean = subprocess.check_output(["lean", "--version"], text=True).strip()
    rev = subprocess.check_output(["lean", "--githash"], text=True).strip()
    require("version 4.19.0," in lean and rev == LOGIC, lean + " " + rev)
    print(lean, flush=True)
    print("Lean revision", rev, flush=True)
    require(source_bytes("lean-toolchain").decode().strip() == "leanprover/lean4:v4.19.0",
            "Wrong toolchain pin")
    config = source_bytes("lakefile.toml").decode()
    require("roots = "+json.dumps(list(UNITS))+"\n" in config and 'rev = "v4.19.0"' in config,
            "Module list or revision does not match Lake configuration")
    graph = json.loads(source_bytes("lake-manifest.json"))
    require(graph["name"] == "endpointalignment", "Wrong Lake project")
    mathlib = next(p for p in graph["packages"] if p["name"] == "mathlib")
    require(mathlib["rev"] == MATHLIB and mathlib["inputRev"] == "v4.19.0",
            "Wrong mathlib pin in package graph")
    print("Manifest mathlib revision", MATHLIB, flush=True)
    require({p.stem for p in HERE.glob("*.lean")} == set(UNITS), "Unexpected source inventory")
    names = []
    closure = {}
    with scratch() as tmp:
        env = os.environ.copy()
        paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
        env["LEAN_PATH"] = os.pathsep.join([str(tmp)] + paths)
        for unit in UNITS:
            name = unit + ".lean"
            data = source_bytes(name)
            text = data.decode("utf-8")
            names.extend(inventory(text))
            imports = [line.split()[1] for line in text.splitlines() if line.startswith("import ")]
            local = {name for name in imports if not name.startswith("Mathlib.")}
            require(local <= set(closure), "Unexpected import or ordering in "+unit)
            closure[unit] = {unit}.union(*(closure[m] for m in local))
            (tmp / name).write_bytes(data)
            report = check_unit(unit, tmp, env)
        require(closure["AxiomChecks"] == set(UNITS), "A local module escaped the final import")
        print(report, end="", flush=True)
        expected = json.loads(source_bytes("dependencies.json"))
        verify_dependencies(names, text, report, expected)
        (tmp / "Rejected.lean").write_text(NEGATIVE, encoding="utf-8")
        check_unit("Rejected", tmp, env, reject=True)
    print("Endpoint alignment replay complete", flush=True)


if __name__ == "__main__":
    main()

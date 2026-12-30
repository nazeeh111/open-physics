"""Rebuild the two-site proof and inspect all named declarations.

Default: compile every non-mathlib dependency required by Cost. The optional
--receipts mode accepts a trusted completed bridge build only after checking
its source and object digests. Both modes compile the submitted proof afresh.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
COMPANION = "255b6a2be2c5270238b972653396d82a7b981eaf"
MATHLIB = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
DANGER = re.compile(r"\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx)\b")
LOCAL = ("TwoSites", "CountSelection", "Acceptance")


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def run(command, directory, env):
    p = subprocess.run(command, check=False, cwd=directory, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(p.returncode == 0 and not re.search(r"\b(?:warning|error):", p.stdout),
            p.stdout or f"{command[0]} exited {p.returncode}")
    return p.stdout.strip()


def lean_environment(lib, ambient):
    env = os.environ.copy()
    if not ambient:
        for key in ("PATH", "LEAN_PATH"):
            paths = run(["lake", "env", "printenv", key], lib, os.environ)
            env[key] = os.pathsep.join(str((lib/path).resolve())
                                       for path in paths.split(os.pathsep) if path)
    version = run(["lean", "--version"], lib, env)
    require("version 4.19.0," in version, "Expected Lean 4.19.0")
    print(version, flush=True)
    return env


def dependency_graph(bridge, companion):
    lib = bridge.parent / "lean"
    packages = json.loads((lib/"lake-manifest.json").read_text())["packages"]
    require(any(p["name"] == "mathlib" and p["rev"] == MATHLIB for p in packages),
            "The project mathlib pin changed")
    files = {}
    for line in (bridge/"companion.sha256").read_text().splitlines():
        expected, name = line.split("  ")
        path = companion/name
        require(path.is_file() and not path.is_symlink() and digest(path) == expected,
                f"Expected {name} from the companion at {COMPANION}")
        if name.endswith(".lean") and name != "Acceptance.lean":
            files[name[:-5].replace("/", ".")] = (companion, path)
    require(len(files) == 38, "Companion manifest changed")
    for p in (lib/"Tradeoffs").glob("*.lean"):
        files["Tradeoffs." + p.stem] = (lib, p)
    files["Tradeoffs"] = (lib, lib/"Tradeoffs.lean")
    for name in ["Balanced", "Cost"]:
        files[name] = (bridge, bridge/(name+".lean"))
    ordered = {}

    def visit(name):
        if name in ordered:
            return
        require(name in files, "Unknown dependency " + name)
        root, path = files[name]
        source = path.read_text()
        require(not DANGER.search(source), "Forbidden declaration in " + name)
        for dep in re.findall(r"^import ([\w.]+)", source, re.MULTILINE):
            if not dep.startswith("Mathlib."):
                visit(dep)
        ordered[name] = (root, path, digest(path))

    visit("Cost")
    return ordered


def object_path(directory, name):
    return (directory / Path(*name.split("."))).with_suffix(".olean")


def compile_source(root, path, obj, env):
    before = digest(path)
    obj.parent.mkdir(parents=True, exist_ok=True)
    output = run(["lean", "-j", "1", "-DwarningAsError=true", "-o", str(obj),
                  str(path.relative_to(root))], root, env)
    require(obj.is_file() and digest(path) == before, "Incomplete build or source changed")
    return output


def validate_receipts(graph, receipts):
    stamp = json.loads((receipts/"stamp.json").read_text())
    for name, (_, path, expected) in graph.items():
        obj = object_path(receipts/"build", name)
        record = json.loads((receipts/(name+".json")).read_text())
        require(expected == stamp[name] == digest(path) and digest(obj) == record[0],
                "Changed receipt or object for " + name)
    return receipts/"build"


def dependencies(env, graph, build, receipts):
    search = [str(build)]
    if receipts is not None:
        search.append(str(validate_receipts(graph, receipts)))
    search.append(env.get("LEAN_PATH", ""))
    env = {**env, "LEAN_PATH": os.pathsep.join(filter(None, search))}
    if receipts is None:
        for name, (root, path, _) in graph.items():
            compile_source(root, path, object_path(build, name), env)
            print("Built", name, flush=True)
    summary = {name: value[-1] for name, value in graph.items()}
    source_hash = sha256(json.dumps(summary, sort_keys=True).encode()).hexdigest()
    require(len(summary) == 45 and source_hash ==
            "2ff451310e74648790876c0c9d57ed308f51f13fe226a8c667fbf5daa86ebe08",
            "Use the project revision specified in README.md")
    print("Dependency mode", "verified trusted cache" if receipts else "fresh sources")
    print("Dependency count", len(summary))
    print("Source map SHA-256", sha256(json.dumps(summary, sort_keys=True).encode()).hexdigest())
    return env


def declarations():
    names = []
    for name, prefix in zip(LOCAL, ["ExactPair", "ExactPair", "TwoSiteAcceptance"]):
        source = (HERE/(name+".lean")).read_text()
        require(not DANGER.search(source), "Forbidden declaration in " + name)
        tokens = re.findall(r"^(theorem|def|structure)\s+(\w+)", source, re.MULTILINE)
        names += [prefix+"."+item for _, item in tokens]
        print(name, "theorems", sum(kind == "theorem" for kind, _ in tokens),
              "definitions and structures", sum(kind != "theorem" for kind, _ in tokens))
    require(len(names) == len(set(names)) and len(names) == 296, "Unexpected declaration set")
    return names


def inspect(build, env, listing):
    compile_source(HERE, HERE/"CountSelection.lean", build/"CountSelection.olean", env)
    compile_source(HERE, HERE/"Acceptance.lean", build/"Acceptance.olean", env)
    print("Independent statement checks passed", flush=True)
    names = declarations()
    report = build/"Axioms.lean"
    report.write_text("import Acceptance\n" +
                      "".join("#print axioms "+name+"\n" for name in names))
    result = run(["lean", "-j", "1", "-DwarningAsError=true", report.name], build, env)
    if listing:
        print(result)
    found = {}
    for theorem, uses in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", result):
        found[theorem] = {x.strip() for x in uses.split(",") if x.strip()}
    for theorem in re.findall(r"'([^']+)' does not depend on any axioms", result):
        found[theorem] = set()
    require(set(names) == set(found), "Missing or unexpected reports " +
            repr(sorted(set(names) ^ set(found))))
    extra = {name: sorted(items-STANDARD) for name, items in found.items() if items-STANDARD}
    require(not extra, "Unexpected axioms " + repr(extra))
    print("Checked axiom lists", len(found))
    print("Axioms used", ", ".join(sorted(set().union(*found.values()))))
    mutation = build/"WrongValue.lean"
    mutation.write_text("import TwoSites\n" +
                        "example : Tradeoffs.W 2 1 = 3 + 3 * Real.sqrt 2 := ExactPair.first_exact\n")
    p = subprocess.run(["lean", "-j", "1", mutation.name], cwd=build, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(p.returncode != 0 and "type mismatch" in p.stdout and "first_exact" in p.stdout,
            "Wrong-value control was not rejected for the expected reason\n" + p.stdout)
    print("The nearby false value was rejected at the expected type", flush=True)


def proofs(args):
    graph = dependency_graph(args.bridge, args.companion)
    env = lean_environment(args.bridge.parent/"lean", args.ambient)
    with TemporaryDirectory(prefix="two-site-lean-", ignore_cleanup_errors=True) as tmp:
        build = Path(tmp)
        env = dependencies(env, graph, build, args.receipts)
        declarations()
        source = HERE/"TwoSites.lean"
        print("TwoSites SHA-256", digest(source), flush=True)
        compile_source(HERE, source, build/"TwoSites.olean", env)
        inspect(build, env, args.listing)
        require(graph == dependency_graph(args.bridge, args.companion), "Dependency drift")
    print(run([sys.executable, "-BSO", "examples.py", "--check", "examples.json"], HERE, env))


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--bridge", type=Path, required=True, help="tradeoffs/bridge")
    p.add_argument("--companion", type=Path, required=True, help="pinned parallel-qsp/lean")
    p.add_argument("--ambient", action="store_true", help="use prepared Lean 4.19 and mathlib")
    p.add_argument("--receipts", type=Path, help="trusted previous dependency build and receipts")
    p.add_argument("--listing", action="store_true", help="emit individual axiom reports")
    args = p.parse_args()
    args.bridge = args.bridge.resolve()
    args.companion = args.companion.resolve()
    if args.receipts is not None:
        args.receipts = args.receipts.resolve()
    proofs(args)


if __name__ == "__main__":
    main()

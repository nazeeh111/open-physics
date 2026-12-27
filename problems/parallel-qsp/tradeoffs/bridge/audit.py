"""Verify external source hashes. Rebuild the companion and the specialization."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import os
import subprocess

HERE = Path(__file__).resolve().parent
PIN = "255b6a2be2c5270238b972653396d82a7b981eaf"
PUBLIC = {"Tradeoffs."+n for n in ["balanced_lower", "balanced_upper", "uniform_obstruction",
                                    "uniform_construction", "worst_case", "balanced_supported",
                                    "balanced_relative", "exchange_upper", "worst_upper",
                                    "combined_upper", "worst_peak"]}


def sources(root):
    manifest = {}
    for entry in (HERE/"companion.sha256").read_text().splitlines():
        digest, name = entry.split("  ")
        file = root/name
        if (not file.is_file() or file.is_symlink() or
                sha256(file.read_bytes()).hexdigest() != digest):
            raise SystemExit(f"Expected {name} from parallel-qsp/lean at {PIN}")
        if name.endswith(".lean") and name != "Acceptance.lean":
            manifest[name[:-5].replace("/", ".")] = file
    if set((root/"PQSP").rglob("*.lean")) != set(manifest.values())-{root/"PQSP.lean"}:
        raise SystemExit("Unexpected companion module set")
    if len(manifest) != 38:
        raise SystemExit("Incomplete module manifest")
    # Recompile the local library from sources before the specialization.
    lib = HERE.parent/"lean"
    for p in sorted((lib/"Tradeoffs").glob("*.lean")):
        manifest["Tradeoffs."+p.stem] = p
    manifest["Tradeoffs"] = lib/"Tradeoffs.lean"
    for p in sorted(HERE.glob("*.lean")):
        manifest[p.stem] = p
    for p in manifest.values():
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", p.read_text()):
            raise SystemExit("Review forbidden declaration in "+p.name)
    return manifest


def run(args, root, env):
    p = subprocess.run(args, cwd=root, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True)
    if p.returncode or re.search(r"\b(?:warning|error):", p.stdout):
        raise SystemExit(p.stdout or "Build failed")
    return p.stdout.strip()


def rebuild(root, lib, ambient):
    manifest = sources(root)
    print("Companion sources matched", PIN, flush=True)
    env = os.environ.copy()
    if not ambient:
        # Lake supplies the toolchain and mathlib from this package.
        for key in ("PATH", "LEAN_PATH"):
            v = run(["lake", "env", "printenv", key], lib, os.environ.copy())
            env[key] = os.pathsep.join(str((lib/c).resolve()) for c in v.split(os.pathsep) if c)
    version = run(["lean", "--version"], lib, env)
    print(version, flush=True)
    if "version 4.19.0," not in version:
        raise SystemExit("Use Lean 4.19.0")
    with TemporaryDirectory(prefix="tradeoffs-lean-") as tmp:
        build = Path(tmp)
        env["LEAN_PATH"] = str(build)+os.pathsep+env.get("LEAN_PATH", "")
        done = set()
        reports = {}

        def make(key):
            if key in done:
                return
            src = manifest[key]
            previous = src.read_bytes()
            for dep in re.findall(r"^import ([\w.]+)", previous.decode(), re.MULTILINE):
                if dep in manifest:
                    make(dep)
            base = HERE if src.parent == HERE else lib if src.is_relative_to(lib) else root
            out = build/src.relative_to(base).with_suffix(".olean")
            out.parent.mkdir(parents=True, exist_ok=True)
            output = run(["lean", "-DwarningAsError=true", "-o", str(out),
                          str(src.relative_to(base))], base, env)
            if not out.is_file() or src.read_bytes() != previous:
                raise SystemExit("Missing output or modified source for "+key)
            if base == HERE:
                print(output, flush=True)
                for thm, ax in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output):
                    reports[thm] = {a.strip() for a in ax.split(",")}
            done.add(key)
            print("Checked", key, flush=True)

        for key in manifest:
            make(key)
        if set(reports) != PUBLIC or any(v-{"propext", "Classical.choice", "Quot.sound"}
                                         for v in reports.values()):
            raise SystemExit("Unexpected axiom reports: "+repr(reports))
        sources(root)
        print("Rebuilt", len(done), "modules. Checked", len(reports), "axiom lists.")


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--companion", type=Path, default=HERE.parents[1]/"lean",
                    help="path to the pinned parallel-qsp/lean directory")
    ap.add_argument("--ambient", action="store_true",
                    help="use a prepared Lean 4.19 and LEAN_PATH with mathlib instead of Lake")
    opts = ap.parse_args()
    rebuild(opts.companion.resolve(), HERE.parent/"lean", opts.ambient)

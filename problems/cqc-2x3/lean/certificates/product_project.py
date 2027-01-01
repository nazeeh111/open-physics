"""Extend a prepared JoinedPurity source tree to the quantitative theorem.

Each mathematical input has a Lean source. This step compares source hashes
and import order only. Run Lake to check the theorems, as described in
CheckedRows.md.
"""
from pathlib import Path
from hashlib import sha256
import argparse
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import verify_physical as physical
from cap_replay import require


def extra():
    data = (HERE/"hosted/product.txt").read_text()
    lines = [s.split() for s in data.splitlines() if s.startswith("JOIN ")]
    pins = {k: h for _, k, h, _ in lines}
    require(len(pins) == len(lines) == 28, "additional sources")
    require(all(re.fullmatch("[a-zA-Z][a-zA-Z_0-9]*", k) and re.fullmatch("[a-f0-9]{64}", h)
                for k, h in pins.items()), "pinned names")
    return pins


def plan(directory):
    target = directory.resolve(strict=True)
    require(target.is_dir() and (target/"lakefile.toml").is_file(), "pass the prepared project")
    generated = target/"CQC"
    require(not generated.is_symlink() and generated.is_dir(), "project modules")
    physical.verify(generated)
    # Reject an incomplete source tree even when the publication includes copies.
    inputs = physical.group_reports((HERE/"hosted/physical.txt").read_text())
    hashes = {n: h for n, (h, _) in inputs.items()}
    extension = extra()
    require(not hashes.keys() & extension.keys(), "duplicate sources")
    hashes.update(extension)
    todo = {}
    for n, expected in hashes.items():
        dest = generated/(n+".lean")
        require(not dest.is_symlink(), n)
        if dest.is_file():
            src = dest
        else:
            require(n in extension, "regenerate the entire premise first: "+n)
            src = HERE/"CQC"/dest.name
            todo[n] = src.read_bytes()
        require(sha256(src.read_bytes()).hexdigest() == expected, n)
    return generated, todo


def check_graph(generated, todo):
    visited, active = set(), set()

    def visit(name):
        if name in visited:
            return
        require(name not in active and re.fullmatch(r"[A-Za-z0-9_]+", name), name)
        active.add(name)
        if name in todo:
            v = todo[name]
        else:
            p = generated/(name+".lean")
            require(p.is_file() and not p.is_symlink(), "missing import "+name)
            v = p.read_bytes()
        for k in re.findall(r"^import CQC\.([A-Za-z0-9_]+)\s*$", v.decode(), re.M):
            visit(k)
        active.remove(name)
        visited.add(name)

    for k in ("RadialExisting", "RadialControl"):
        visit(k)
    require(set(extra()) <= visited, "unreachable input")
    print("Located", len(visited), "distinct CQC modules for the quantitative proof and controls.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="new project prepared by sector_project.py")
    parser.add_argument("--check", action="store_true", help="read and verify without installing modules")
    args = parser.parse_args()
    generated, todo = plan(args.project)
    check_graph(generated, todo)
    print("Matched 237 distinct source digests with the hosted product build.")
    if args.check:
        return
    for n, data in todo.items():
        target = generated/(n+".lean")
        with target.open("xb") as f:
            f.write(data)
        require(target.read_bytes() == data, n)
    print("Added", len(todo), "modules. Run lake build CQC.RadialExisting CQC.RadialControl.")


if __name__ == "__main__":
    main()

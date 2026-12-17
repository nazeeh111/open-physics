#!/usr/bin/env python3
"""Verify an exact copy of the archived sources and optionally run them."""
import argparse
import gzip
import hashlib
import io
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
PAPER = HERE.parents[1] / "paper"
ARCHIVE = PAPER / "arxiv" / "biases.tar.gz"
SOURCES = {"biases.tex": PAPER / "biases.tex"}
CHECKS = ("verify_cap.py", "independent.py", "control.py", "examples.py",
          "ceiling.py", "limit.py", "alternate.py", "obstruction.py", "orientations.py")
INPUTS = CHECKS + ("planes.txt",)
SOURCES.update({"anc/"+name: HERE / name for name in INPUTS})
EPOCH = 1796083200


def check(ok, message):
    if not ok:
        raise ValueError(message)


def members():
    return {name: path.read_bytes() for name, path in SOURCES.items()}


def manifest(files):
    return "".join(f"{hashlib.sha256(data).hexdigest()}  {name}\n"
                   for name, data in sorted(files.items()))


def pack(path, files):
    with Path(path).open("xb") as target:
        with gzip.GzipFile(filename="", mode="wb", fileobj=target, mtime=0) as stream:
            with tarfile.open(fileobj=stream, mode="w", format=tarfile.USTAR_FORMAT) as arc:
                for name, data in sorted(files.items()):
                    item = tarfile.TarInfo(name)
                    item.mtime = EPOCH
                    item.mode = 0o644
                    item.size = len(data)
                    arc.addfile(item, io.BytesIO(data))


def extract(archive, root, files):
    seen = set()
    with tarfile.open(archive, "r:gz") as arc:
        for item in arc:
            name = item.name
            check(name in files and name not in seen and item.isreg(),
                  f"unexpected archive entry {name!r}")
            check(item.size == len(files[name]), f"size of {name!r}")
            data = arc.extractfile(item).read()
            check(data == files[name], f"contents of {name!r}")
            seen.add(name)
            destination = root / name
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(data)
    check(seen == set(files), "missing source")


def compile_pdf(root):
    env = dict(os.environ, SOURCE_DATE_EPOCH=str(EPOCH), FORCE_SOURCE_DATE="1", TZ="UTC")
    for _ in range(3):
        run = subprocess.run(["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                              "-halt-on-error", "biases.tex"], cwd=root, env=env,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if run.returncode:
            raise RuntimeError(run.stdout[-1600:].decode(errors="replace"))
    log = (root / "biases.log").read_text(errors="replace")
    for marker in ["Overfull", "Underfull", "Warning:", "Missing character", "undefined references"]:
        check(marker not in log, f"TeX diagnostic {marker}")
    print(next(line for line in log.splitlines() if "Output written on" in line))
    return (root / "biases.pdf").read_bytes()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="run all nine checks")
    parser.add_argument("--build", action="store_true", help="compile the extracted paper")
    parser.add_argument("--compare", action="store_true", help="also require identical PDF bytes")
    parser.add_argument("--pack", type=Path, help="repack to an unused path and check the copy")
    args = parser.parse_args()
    files = members()
    check(manifest(files) == (HERE / "inputs.sha256").read_text(), "SHA-256 mismatch")
    path = args.pack or ARCHIVE
    if args.pack:
        pack(path, files)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        extract(path, root, files)
        print("TeX source and ten proof inputs match.", flush=True)
        if args.replay:
            for script in CHECKS:
                subprocess.run([sys.executable, "-I", "-B", script],
                               cwd=root / "anc", check=True)
        if args.build or args.compare:
            data = compile_pdf(root)
            if args.compare:
                check(data == (PAPER / "biases.pdf").read_bytes(), "different PDF bytes")
                print("Identical PDF.")


if __name__ == "__main__":
    main()

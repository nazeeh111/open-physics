"""Validate the exact arXiv source archive, optionally replay or typeset it."""
import argparse
import gzip
from hashlib import sha256
from io import BytesIO
import os
from pathlib import Path
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[2]
here = root / "checks" / "lift"
paper = root / "paper"
target = paper / "arxiv" / "lift.tar.gz"
epoch = 1797724800  # 20 December 2026, UTC
anc = ["replay.py", "direct.py"]


def files():
    data = {"lift.tex": (paper / "lift.tex").read_bytes()}
    for name in sorted(anc):
        data["anc/"+name] = (here / name).read_bytes()
    return data


def pack(data):
    out = BytesIO()
    with gzip.GzipFile(fileobj=out, mode="wb", mtime=0) as f:
        with tarfile.open(fileobj=f, mode="w", format=tarfile.USTAR_FORMAT) as tar:
            for name, contents in data.items():
                item = tarfile.TarInfo(name)
                item.size = len(contents)
                item.mode = 0o644
                item.mtime = epoch
                tar.addfile(item, BytesIO(contents))
    with target.open("xb") as f:
        f.write(out.getvalue())


def unpack(data, d):
    seen = set()
    with tarfile.open(target, mode="r:gz") as tar:
        for item in tar:
            name = item.name
            if name not in data or name in seen or not item.isreg():
                raise ValueError("unexpected archive member "+name)
            b = tar.extractfile(item).read()
            if b != data[name]:
                raise ValueError("nonmatching file "+name)
            seen.add(name)
            (d/name).parent.mkdir(parents=True, exist_ok=True)
            (d/name).write_bytes(b)
    if set(data) != seen:
        raise ValueError("incomplete source bundle")
    print("Source archive matches all", len(seen), "files.", flush=True)


def build(d):
    opts = dict(os.environ, SOURCE_DATE_EPOCH=str(epoch), FORCE_SOURCE_DATE="1", TZ="UTC")
    for _ in range(3):
        p = subprocess.run(["pdflatex", "-no-shell-escape", "-interaction=nonstopmode", "-halt-on-error",
                            "lift.tex"], cwd=d, env=opts, stdout=subprocess.PIPE)
        if p.returncode:
            print(p.stdout.decode(errors="replace")[-2400:])
            p.check_returncode()
    for line in (d / "lift.log").read_text(errors="replace").splitlines():
        if "Overfull" in line or "Warning:" in line or "Missing character:" in line:
            raise ValueError(line)
        if line.startswith("Output written on"):
            print(line)
    return d / "lift.pdf"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--pack", action="store_true", help="write the archive if absent")
    p.add_argument("--replay", action="store_true", help="repeat the exact and direct checks with Python 3.11+")
    p.add_argument("--build", action="store_true", help="typeset the extracted article")
    p.add_argument("--compare", action="store_true", help="also require byte identity to the PDF")
    p.add_argument("--output", type=Path, help="save the built PDF at a new path")
    args = p.parse_args()
    data = files()
    if args.pack:
        pack(data)
    with TemporaryDirectory() as path:
        d = Path(path)
        unpack(data, d)
        if args.replay:
            subprocess.run([sys.executable, "-IB", "anc/replay.py"], cwd=d, check=True)
            subprocess.run([sys.executable, "-IB", "anc/direct.py"], cwd=d, check=True)
        if args.build or args.compare or args.output:
            f = build(d)
            print("PDF SHA-256", sha256(f.read_bytes()).hexdigest())
            if args.compare and f.read_bytes() != (paper/"lift.pdf").read_bytes():
                raise ValueError("Different PDF. Check TeX, font and package versions.")
            if args.output:
                with args.output.open("xb") as h:
                    h.write(f.read_bytes())
    print("OK")


if __name__ == "__main__":
    main()

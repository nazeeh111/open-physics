"""Build and check the source bundle from its own extracted members."""

import argparse
import gzip
import hashlib
import os
import re
import subprocess
import sys
import tarfile
import tempfile
from io import BytesIO
from pathlib import Path

PROJECT = Path(__file__).resolve().parent
RUNS = {
    "measurements": ["measurements/checks/run.py"],
    "flags": ["flags/checks/controls.py", "flags/audit/pencils.py"],
}
SOURCES = {
    "measurements": [
        "measurements/checks/" + s for s in
        ("README.md", "run.py", "all.cpp", "labelled.py", "independent.py", "bounds.py")
    ],
    "flags": [
        "flags/checks/README.md", "flags/checks/prune.py", "flags/checks/examples.py",
        "flags/checks/controls.py", "flags/audit/verify.py", "flags/audit/pencils.py",
        "spaces/checks/solve.py", "spaces/checks/examples.py", "spaces/audit/verify.py",
    ],
}
EPOCH = 1798761600  # 1 January 2027, 00:00 UTC
WARN = re.compile(
    r"Overfull \\[hv]box|Underfull \\[hv]box|(?:Class|Package|LaTeX)[^\n]* Warning:|"
    r"Missing character:|pdfTeX warning|Rerun to get|^! ",
    re.MULTILINE,
)


def materials(stem):
    paper = PROJECT / stem
    files = {p.name: p.read_bytes() for p in paper.glob("*.tex")}
    for path in SOURCES[stem]:
        files["anc/" + path] = (PROJECT / path).read_bytes()
    if stem + ".tex" not in files:
        raise ValueError("manuscript missing")
    return files


def pack(files):
    stream = BytesIO()
    with gzip.GzipFile(fileobj=stream, filename="", mode="wb", mtime=0) as gz:
        with tarfile.open(fileobj=gz, mode="w", format=tarfile.USTAR_FORMAT) as out:
            for name, data in sorted(files.items()):
                item = tarfile.TarInfo(name)
                item.mtime = EPOCH
                item.mode = 0o644
                item.size = len(data)
                out.addfile(item, BytesIO(data))
    return stream.getvalue()


def readback(package, files, root):
    seen = set()
    with tarfile.open(fileobj=BytesIO(package), mode="r:gz") as src:
        for f in src:
            if not f.isfile() or f.name not in files or f.name in seen:
                raise ValueError("unexpected archive entry " + f.name)
            seen.add(f.name)
            actual = src.extractfile(f).read()
            if files[f.name] != actual:
                raise ValueError("archive mismatch at " + f.name)
            dest = root / f.name
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(actual)
    if seen != set(files):
        raise ValueError("missing files " + repr(set(files) - seen))


def typeset(root, stem):
    env = os.environ.copy()
    for key in ("TEXINPUTS", "BIBINPUTS", "BSTINPUTS", "TEXMFOUTPUT"):
        env.pop(key, None)
    env.update(
        TZ="UTC",
        SOURCE_DATE_EPOCH=str(EPOCH),
        FORCE_SOURCE_DATE="1",
        TEXMFHOME=str(root / "texmf-home"),
        TEXMFVAR=str(root / "texmf-var"),
        TEXMFCONFIG=str(root / "texmf-config"),
    )
    cmd = [
        "pdflatex",
        "-no-shell-escape",
        "-halt-on-error",
        "-interaction=nonstopmode",
        "-file-line-error",
        (stem + ".tex"),
    ]
    for _ in range(3):
        status = subprocess.run(
            cmd, cwd=root, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
        )
        if status.returncode:
            raise RuntimeError(status.stdout[-2800:].decode(errors="replace"))
    log = (root / (stem + ".log")).read_text(errors="replace")
    issues = [log[m.start() : m.start() + 200] for m in WARN.finditer(log)]
    if issues:
        raise RuntimeError("\n".join(issues))
    pdf = (root / (stem + ".pdf")).read_bytes()
    if not pdf.startswith(b"%PDF-") or not pdf.rstrip().endswith(b"%%EOF"):
        raise ValueError("invalid PDF structure")
    print(re.search(rf"Output written on {stem}\.pdf .*", log)[0], flush=True)
    return pdf


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--write", action="store_true", help="replace source package and PDF"
    )
    ap.add_argument("--match", action="store_true", help="require identical PDF bytes")
    ap.add_argument("stem", choices=RUNS)
    ap.add_argument("--audit", action="store_true", help="check the mathematics from the archive")
    args = ap.parse_args()
    stem = args.stem
    tarball = PROJECT / stem / "arxiv" / (stem + ".tar.gz")
    target = PROJECT / stem / (stem + ".pdf")
    files = materials(stem)
    bundle = pack(files) if args.write else tarball.read_bytes()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        readback(bundle, files, root)
        print("All", len(files), "archive members match.", flush=True)
        pdf = typeset(root, stem)
        if args.match and pdf != target.read_bytes():
            raise ValueError("PDF bytes differ. Exact matching requires the same TeX environment.")
        if args.audit:
            for task in RUNS[stem]:
                subprocess.run(
                    [sys.executable, "-IBu", task], cwd=root / "anc", check=True
                )
    if args.write:
        tarball.parent.mkdir(exist_ok=True)
        tarball.write_bytes(bundle)
        target.write_bytes(pdf)
    for name, data in [(tarball.name, bundle), (target.name, pdf)]:
        print(hashlib.sha256(data).hexdigest(), name)


if __name__ == "__main__":
    main()

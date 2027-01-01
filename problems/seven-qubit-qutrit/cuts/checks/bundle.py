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

CHECK = Path(__file__).resolve().parent
PAPER = CHECK.parent
TARBALL = PAPER / "arxiv" / "cuts.tar.gz"
PDF = PAPER / "cuts.pdf"
EPOCH = 1798761600  # 1 January 2027, 00:00 UTC
WARN = re.compile(
    r"Overfull \\[hv]box|Underfull \\[hv]box|(?:Class|Package|LaTeX)[^\n]* Warning:|"
    r"Missing character:|pdfTeX warning|Rerun to get|^! ",
    re.MULTILINE,
)


def materials():
    files = {p.name: p.read_bytes() for p in PAPER.glob("*.tex")}
    for group, items in {
        "checks": ["README.md", "span.py", "ranks.py", "example.json", "controls.py"],
        "audit": ["identities.py", "ranks.py", "span.py"],
    }.items():
        for name in items:
            files["anc/" + group + "/" + name] = (PAPER / group / name).read_bytes()
    if "cuts.tex" not in files or "anc/checks/span.py" not in files:
        raise ValueError("manuscript or verification entry missing")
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


def typeset(root):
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
        "cuts.tex",
    ]
    for _ in range(3):
        status = subprocess.run(
            cmd, cwd=root, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
        )
        if status.returncode:
            raise RuntimeError(status.stdout[-2800:].decode(errors="replace"))
    log = (root / "cuts.log").read_text(errors="replace")
    issues = [log[m.start() : m.start() + 200] for m in WARN.finditer(log)]
    if issues:
        raise RuntimeError("\n".join(issues))
    pdf = (root / "cuts.pdf").read_bytes()
    if not pdf.startswith(b"%PDF-") or not pdf.rstrip().endswith(b"%%EOF"):
        raise ValueError("invalid PDF structure")
    print(re.search(r"Output written on cuts.pdf .*", log)[0], flush=True)
    return pdf


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--write", action="store_true", help="replace source package and PDF"
    )
    ap.add_argument("--match", action="store_true", help="require identical PDF bytes")
    ap.add_argument(
        "--replay", action="store_true", help="replay the bundled mathematical checks"
    )
    ap.add_argument("--audit", action="store_true", help="run the independent checks")
    args = ap.parse_args()
    files = materials()
    bundle = pack(files) if args.write else TARBALL.read_bytes()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        readback(bundle, files, root)
        print("All", len(files), "archive members match.", flush=True)
        pdf = typeset(root)
        if args.match and pdf != PDF.read_bytes():
            raise ValueError(
                "PDF byte mismatch. Matching requires the same TeX environment."
            )
        if args.replay or args.audit:
            tasks = [["checks/controls.py"]]
            if args.audit:
                tasks.append(["audit/identities.py"])
                primary = subprocess.check_output(
                    [sys.executable, "-IBu", "checks/ranks.py", "--json"], cwd=root / "anc"
                )
                subprocess.run(
                    [sys.executable, "-IBu", "audit/ranks.py"], cwd=root / "anc",
                    input=primary, check=True
                )
            else:
                tasks.append(["checks/ranks.py"])
            for cmd in tasks:
                subprocess.run(
                    [sys.executable, "-IBu", *cmd], cwd=root / "anc", check=True
                )
    if args.write:
        TARBALL.parent.mkdir(exist_ok=True)
        TARBALL.write_bytes(bundle)
        PDF.write_bytes(pdf)
    for name, data in [(TARBALL.name, bundle), (PDF.name, pdf)]:
        print(hashlib.sha256(data).hexdigest(), name)


if __name__ == "__main__":
    main()

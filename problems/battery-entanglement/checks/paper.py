"""Verify the source archive and compile a clean copy of its root-level TeX.

Adapted from the companion battery-locality/checks/paper.py.
Python 3.11+, pdfLaTeX."""

import argparse
import gzip
import hashlib
import os
import re
import subprocess
import tarfile
import tempfile
from io import BytesIO
from pathlib import Path

from certificates import SUITES

PAPER = Path(__file__).resolve().parents[1] / "paper"
EPOCH = 1798416000  # 28 December 2026, 00:00 UTC
WARN = re.compile(
    r"Overfull \\[hv]box|Underfull \\[hv]box|(?:Class|Package|LaTeX)[^\n]* Warning:|"
    r"Missing character:|pdfTeX warning|Rerun to get|^! ",
    re.MULTILINE,
)


def members(name, data):
    root = Path(__file__).resolve().parent
    files = {name: data}
    files["anc/README.txt"] = (
        "Finite proof certificates for the charging manuscript\n\n"
        "From the extracted source directory run python3 -OB anc/certificates.py\n"
        "with Python 3.11+ and NumPy 2+. The scripts use no network access.\n"
        "eighth.py checks the rotation bounds. proof14.py checks integer\n"
        "identities with fourteen.txt. odd_benchmark.py checks the Rains range.\n"
        "The main equal-weight relative-entropy formula is analytic.\n"
    ).encode("ascii")
    for script in ("certificates", *SUITES):
        files[f"anc/{script}.py"] = (root / f"{script}.py").read_bytes()
    files["anc/fourteen.txt"] = gzip.decompress((root / "fourteen.txt.gz").read_bytes())
    return files


def package(name, data):
    stream = BytesIO()
    with (
        gzip.GzipFile(fileobj=stream, filename="", mode="wb", mtime=0) as gz,
        tarfile.open(fileobj=gz, mode="w", format=tarfile.USTAR_FORMAT) as archive,
    ):
        for path, content in members(name, data).items():
            member = tarfile.TarInfo(path)
            member.size = len(content)
            member.mtime = EPOCH
            member.mode = 0o644
            archive.addfile(member, BytesIO(content))
    return stream.getvalue()


def readback(name, source, bundle):
    expected = members(name, source)
    with tarfile.open(fileobj=BytesIO(bundle), mode="r:gz") as archive:
        items = archive.getmembers()
        if [item.name for item in items] != list(expected):
            raise ValueError("Unexpected file names or order in the source archive")
        for item in items:
            if (
                not item.isfile()
                or archive.extractfile(item).read() != expected[item.name]
            ):
                raise ValueError(f"Archive member mismatch at {item.name}")
    return source


def compile_pdf(name, data):
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as dirname:
        folder = Path(dirname)
        (folder / name).write_bytes(data)
        env = os.environ.copy()
        for key in ("TEXINPUTS", "BIBINPUTS", "BSTINPUTS", "TEXMFOUTPUT"):
            env.pop(key, None)
        env.update(
            TZ="UTC",
            SOURCE_DATE_EPOCH=str(EPOCH),
            FORCE_SOURCE_DATE="1",
            TEXMFHOME=str(folder / "texmf-home"),
            TEXMFVAR=str(folder / "texmf-var"),
            TEXMFCONFIG=str(folder / "texmf-config"),
        )
        cmd = [
            "pdflatex",
            "-no-shell-escape",
            "-halt-on-error",
            "-interaction=nonstopmode",
            "-file-line-error",
            name,
        ]
        for _ in range(3):
            run = subprocess.run(
                cmd,
                cwd=folder,
                check=False,
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )
            if run.returncode:
                raise RuntimeError(run.stdout[-2200:].decode(errors="replace"))
        log = (folder / "initial.log").read_text(errors="replace")
        errors = [log[m.start() : m.start() + 220] for m in WARN.finditer(log)]
        if errors:
            raise RuntimeError("\n".join(errors))
        pdf = (folder / "initial.pdf").read_bytes()
        if not pdf.startswith(b"%PDF-") or not pdf.rstrip().endswith(b"%%EOF"):
            raise ValueError("Unexpected PDF structure")
        return pdf


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--write", action="store_true", help="rebuild the source package and PDF"
    )
    ap.add_argument(
        "--match", action="store_true", help="require identical PDF and archive bytes"
    )
    args = ap.parse_args()
    source, pdfpath = PAPER / "initial.tex", PAPER / "initial.pdf"
    tarpath = PAPER / "arxiv" / "initial.tar.gz"
    data = source.read_bytes()
    bundle = package(source.name, data) if args.write else tarpath.read_bytes()
    if args.match and package(source.name, data) != tarpath.read_bytes():
        raise ValueError("Archive bytes differ. Use the same gzip and Python versions.")
    pdf = compile_pdf(source.name, readback(source.name, data, bundle))
    if args.match and pdfpath.read_bytes() != pdf:
        raise ValueError(
            "PDF differs. Byte equality requires the same TeX environment."
        )
    if args.write:
        tarpath.parent.mkdir(exist_ok=True)
        tarpath.write_bytes(bundle)
        pdfpath.write_bytes(pdf)
    for name, contents in [
        (source.name, data),
        (tarpath.name, bundle),
        ("clean PDF", pdf),
    ]:
        print(hashlib.sha256(contents).hexdigest(), name)


if __name__ == "__main__":
    main()

"""Compile a clean copy of the single-file arXiv bundle. Python 3.11+, pdfLaTeX."""
import argparse
import gzip
import hashlib
from io import BytesIO
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile

PAPER = Path(__file__).resolve().parents[1] / "paper"
EPOCH = 1797206400  # 14 December 2026, 00:00 UTC
WARN = re.compile(r'Overfull \\[hv]box|Underfull \\[hv]box|(?:Class|Package|LaTeX)[^\n]* Warning:|'
                  r'Missing character:|pdfTeX warning|Rerun to get|^! ', re.MULTILINE)


def package(name, data):
    stream = BytesIO()
    with gzip.GzipFile(fileobj=stream, filename="", mode="wb", mtime=0) as gz:
        with tarfile.open(fileobj=gz, mode="w", format=tarfile.USTAR_FORMAT) as archive:
            member = tarfile.TarInfo(name)
            member.size = len(data)
            member.mtime = EPOCH
            member.mode = 0o644
            archive.addfile(member, BytesIO(data))
    return stream.getvalue()


def readback(name, source, bundle):
    with tarfile.open(fileobj=BytesIO(bundle), mode="r:gz") as archive:
        (item,) = archive.getmembers()
        if not item.isfile() or item.name != name:
            raise ValueError("Expected only the root-level manuscript")
        actual = archive.extractfile(item).read()
    if actual != source:
        raise ValueError("Source archive differs from the manuscript")
    return actual


def compile_pdf(name, data):
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as dirname:
        folder = Path(dirname)
        (folder/name).write_bytes(data)
        env = os.environ.copy()
        for key in ("TEXINPUTS", "BIBINPUTS", "BSTINPUTS", "TEXMFOUTPUT"):
            env.pop(key, None)
        env.update(TZ="UTC", SOURCE_DATE_EPOCH=str(EPOCH), FORCE_SOURCE_DATE="1",
                   TEXMFHOME=str(folder/"texmf-home"), TEXMFVAR=str(folder/"texmf-var"),
                   TEXMFCONFIG=str(folder/"texmf-config"))
        cmd = ["pdflatex", "-no-shell-escape", "-halt-on-error",
               "-interaction=nonstopmode", "-file-line-error", name]
        for _ in range(3):
            run = subprocess.run(cmd, cwd=folder, env=env, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT)
            if run.returncode:
                raise RuntimeError(run.stdout[-2200:].decode(errors="replace"))
        log = (folder/"locality.log").read_text(errors="replace")
        errors = [log[m.start():m.start()+220] for m in WARN.finditer(log)]
        if errors:
            raise RuntimeError("\n".join(errors))
        pdf = (folder/"locality.pdf").read_bytes()
        if not pdf.startswith(b"%PDF-") or not pdf.rstrip().endswith(b"%%EOF"):
            raise ValueError("Unexpected PDF structure")
        return pdf


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true", help="rebuild the published source and PDF")
    ap.add_argument("--match", action="store_true", help="also require identical PDF bytes")
    args = ap.parse_args()
    source, pdfpath = PAPER/"locality.tex", PAPER/"locality.pdf"
    tarpath = PAPER/"arxiv"/"locality.tar.gz"
    data = source.read_bytes()
    bundle = package(source.name, data) if args.write else tarpath.read_bytes()
    pdf = compile_pdf(source.name, readback(source.name, data, bundle))
    if args.match and pdfpath.read_bytes() != pdf:
        raise ValueError("PDF differs. Byte equality requires the same TeX environment.")
    if args.write:
        tarpath.parent.mkdir(exist_ok=True)
        tarpath.write_bytes(bundle)
        pdfpath.write_bytes(pdf)
    for name, contents in [(source.name, data), (tarpath.name, bundle), ("clean PDF", pdf)]:
        print(hashlib.sha256(contents).hexdigest(), name)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Package standalone amsart manuscripts, then compile from the archive.

By default, verify the archived source and rebuild it without changing
the release. --match also checks byte equality of the PDF (same TeX stack).
--write produces the source tarballs and PDFs after clean builds.
"""
from argparse import ArgumentParser
import gzip
from hashlib import sha256
from io import BytesIO
import os
from pathlib import Path
import re
import subprocess
import tarfile
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
DIST = HERE / "arxiv"
EPOCH = 1797033600  # 2026-12-12T00:00:00Z
PROBLEMS = re.compile(
    r"Overfull \\[hv]box|Underfull \\[hv]box|LaTeX (?:Font )?Warning:|"
    r"Package .*? Warning:|Class .*? Warning:|^! |Missing character:|"
    r"pdfTeX warning|destination with the same identifier|Rerun to get",
    re.MULTILINE,
)


def pack(source):
    """One source at the root, no build products, paths or user metadata."""
    data = source.read_bytes()
    if not re.search(rb"\\documentclass(?:\[[^]]*\])?\{amsart\}", data):
        raise ValueError(f"{source.name} is not an amsart source")
    stream = BytesIO()
    with gzip.GzipFile(filename="", fileobj=stream, mode="wb", mtime=0,
                       compresslevel=9) as gz:
        with tarfile.open(fileobj=gz, mode="w", format=tarfile.USTAR_FORMAT) as out:
            item = tarfile.TarInfo(source.name)
            item.size = len(data)
            item.mode = 0o644
            item.mtime = EPOCH
            out.addfile(item, BytesIO(data))
    return stream.getvalue()


def unpack(blob, source):
    with tarfile.open(fileobj=BytesIO(blob), mode="r:gz") as archive:
        [item] = archive.getmembers()
        if not item.isfile() or item.name != source.name:
            raise ValueError("Expected exactly the top-level TeX source")
        data = archive.extractfile(item).read()
    if data != source.read_bytes():
        raise ValueError(f"Stale archive for {source.name}")
    return data


def clean_build(source, data):
    with TemporaryDirectory(dir=HERE, prefix=".check-", ignore_cleanup_errors=True) as temp:
        folder = Path(temp)
        (folder / source.name).write_bytes(data)
        env = os.environ.copy()
        for key in ("TEXINPUTS", "BIBINPUTS", "BSTINPUTS", "TEXMFOUTPUT"):
            env.pop(key, None)
        env.update(TZ="UTC", SOURCE_DATE_EPOCH=str(EPOCH), FORCE_SOURCE_DATE="1",
                   TEXMFHOME=str(folder / "texmf-home"), TEXMFVAR=str(folder / "texmf-var"),
                   TEXMFCONFIG=str(folder / "texmf-config"))
        command = ["pdflatex", "-no-shell-escape", "-halt-on-error",
                   "-interaction=nonstopmode", "-file-line-error", "-recorder",
                   source.name]
        for _ in range(3):
            run = subprocess.run(command, cwd=folder, env=env, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT)
            if run.returncode:
                raise RuntimeError(run.stdout[-2200:].decode(errors="replace"))
        log = (folder / source.with_suffix(".log").name).read_text(errors="replace")
        match = PROBLEMS.search(log)
        if match:
            raise RuntimeError(f"{source.name} build diagnostics\n" +
                               log[match.start():match.start()+440])
        pdf = (folder / source.with_suffix(".pdf").name).read_bytes()
        if not pdf.startswith(b"%PDF-") or not pdf.rstrip().endswith(b"%%EOF"):
            raise ValueError("Unexpected PDF structure")
        return pdf


def main():
    parser = ArgumentParser(description=__doc__)
    flags = parser.add_mutually_exclusive_group()
    flags.add_argument("--write", action="store_true", help="write release files")
    flags.add_argument("--match", action="store_true", help="require same PDF bytes")
    parser.add_argument("papers", nargs="*", help="optional manuscript stems")
    args = parser.parse_args()
    targets = {p.stem: p for p in sorted(HERE.glob("*.tex"))
               if b"{amsart}" in p.read_bytes()}
    if not targets:
        parser.error("no standalone amsart manuscripts")
    for name in args.papers or targets:
        if name not in targets:
            parser.error(f"unknown manuscript {name}")
        source = targets[name]
        tar = DIST / (name + ".tar.gz")
        output = source.with_suffix(".pdf")
        blob = pack(source) if args.write else tar.read_bytes()
        pdf = clean_build(source, unpack(blob, source))
        if args.write:
            DIST.mkdir(exist_ok=True)
            tar.write_bytes(blob)
            output.write_bytes(pdf)
        if args.match and pdf != output.read_bytes():
            raise ValueError(f"{name} PDF differs from the release. Check the TeX version.")
        print(name, "source", sha256(source.read_bytes()).hexdigest(),
              "archive", sha256(blob).hexdigest(), "rebuilt PDF", sha256(pdf).hexdigest(),
              flush=True)


if __name__ == "__main__":
    main()

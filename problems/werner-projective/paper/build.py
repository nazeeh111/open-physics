#!/usr/bin/env python3
"""Build the paper from the source archive and check its contents and log.

With --write, create the archive and PDF after two clean builds agree.
With --match, also require the existing PDF to be byte-identical.
"""

from argparse import ArgumentParser
from gzip import GzipFile
from hashlib import sha256
from io import BytesIO
import os
from pathlib import Path
import re
from subprocess import run, PIPE, STDOUT
from tarfile import TarInfo, USTAR_FORMAT, open as open_tar
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
EPOCH = 1797292800
DIAGNOSTIC = re.compile(
    r"Overfull \\[hv]box|Underfull \\[hv]box|Missing character:|"
    r"LaTeX (?:Font )?Warning:|Package .*? Warning:|Class .*? Warning:|"
    r"pdfTeX warning|destination with the same identifier|Rerun to get|^! ",
    re.MULTILINE,
)


def content(source):
    checks = HERE.parent / ("checks" if source.stem == "werner" else source.stem)
    files = {source.name: source.read_bytes()}
    if source.stem == "violation":
        for name in ("primary", "independent"):
            directory = checks / name
            if directory.is_symlink() or not directory.is_dir():
                raise ValueError(directory)
            for file in sorted(directory.iterdir()):
                if file.suffix in (".cpp", ".hpp"):
                    if file.is_symlink() or not file.is_file():
                        raise ValueError(file)
                    files[f"anc/{name}/{file.name}"] = file.read_bytes()
    for file in sorted(checks.iterdir()):
        if (
            (source.stem, file.name) in {("spiral", "signs.bin"), ("violation", "charts.bin")}
            or file.name in ("README.md", "SHA256SUMS")
            or file.suffix in (".cpp", ".py", ".json")
        ):
            if file.is_symlink() or not file.is_file():
                raise ValueError(file)
            files["anc/" + file.name] = file.read_bytes()
    if "anc/verify.py" not in files or "anc/README.md" not in files:
        raise ValueError("Missing verifier or instructions")
    return files


def archive(files):
    stream = BytesIO()
    with GzipFile(fileobj=stream, mode="wb", mtime=0, filename="") as g:
        with open_tar(fileobj=g, mode="w", format=USTAR_FORMAT) as t:
            for name, data in files.items():
                item = TarInfo(name)
                item.mtime = EPOCH
                item.size = len(data)
                item.mode = 0o644
                t.addfile(item, BytesIO(data))
    return stream.getvalue()


def readback(blob, expected):
    fresh = {}
    with open_tar(fileobj=BytesIO(blob), mode="r:gz") as t:
        for item in t:
            if not item.isfile() or item.name not in expected or item.name in fresh:
                raise ValueError(f"Unexpected member {item.name}")
            fresh[item.name] = t.extractfile(item).read()
    if fresh != expected:
        raise ValueError("Archive differs from source or checks")
    return fresh


def clean(files, source):
    with TemporaryDirectory(prefix="werner-tex-", ignore_cleanup_errors=True) as tmp:
        folder = Path(tmp)
        for name, data in files.items():
            f = folder / name
            f.parent.mkdir(parents=True, exist_ok=True)
            f.write_bytes(data)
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
        argv = [
            "pdflatex",
            "-no-shell-escape",
            "-interaction=nonstopmode",
            "-halt-on-error",
            "-file-line-error",
            "-recorder",
            source.name,
        ]
        for _ in range(3):
            r = run(argv, cwd=folder, env=env, stdout=PIPE, stderr=STDOUT)
            if r.returncode:
                raise RuntimeError(r.stdout[-2400:].decode(errors="replace"))
        log = (folder / source.with_suffix(".log").name).read_text(errors="replace")
        diag = DIAGNOSTIC.search(log)
        if diag:
            raise RuntimeError(log[diag.start() : diag.start() + 600])
        pdf = (folder / source.with_suffix(".pdf").name).read_bytes()
        if not pdf.startswith(b"%PDF-") or not pdf.rstrip().endswith(b"%%EOF"):
            raise ValueError("Unexpected PDF structure")
        print(re.search(r"Output written on [^\n]+", log).group(), flush=True)
        return pdf


def main():
    ap = ArgumentParser(description=__doc__)
    group = ap.add_mutually_exclusive_group()
    group.add_argument("--write", action="store_true", help="rebuild the release")
    group.add_argument(
        "--match", action="store_true", help="require the same PDF bytes"
    )
    ap.add_argument(
        "--paper", choices=("werner", "five", "transport", "weight", "rank", "symmetry", "cubic", "sectoral", "gain", "band", "stationary", "spiral", "violation"), default="werner"
    )
    args = ap.parse_args()
    source = HERE / (args.paper + ".tex")
    output = source.with_suffix(".pdf")
    bundle = HERE / "arxiv" / (args.paper + ".tar.gz")
    files = content(source)
    blob = archive(files) if args.write else bundle.read_bytes()
    fresh = readback(blob, files)
    print("Checked archive members", len(fresh), flush=True)
    pdf = clean(fresh, source)
    if args.write:
        if pdf != clean({source.name: source.read_bytes()}, source):
            raise ValueError("Direct and bundled builds differ")
        bundle.parent.mkdir(exist_ok=True)
        bundle.write_bytes(blob)
        output.write_bytes(pdf)
    if args.match and pdf != output.read_bytes():
        raise ValueError("PDF differs. Compare the TeX distribution and font versions.")
    print("SHA256", sha256(blob).hexdigest(), bundle.name)
    print("SHA256", sha256(pdf).hexdigest(), output.name)


if __name__ == "__main__":
    main()

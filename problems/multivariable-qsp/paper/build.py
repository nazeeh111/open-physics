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
EPOCH = 1797724800
DIAGNOSTIC = re.compile(
    r"Overfull \\[hv]box|Underfull \\[hv]box|Missing character:|"
    r"LaTeX (?:Font )?Warning:|Package .*? Warning:|Class .*? Warning:|"
    r"pdfTeX warning|destination with the same identifier|Rerun to get|^! ",
    re.MULTILINE,
)


def content(source):
    checks = [
        "README.md", "requirements.txt", "algebraic.py", "data.py", "factor.py",
        "solve.py", "verify.py", "corners.py", "minors.py", "paths.py", "tests.py",
    ]
    examples = ("absolute cube fixed-prime monomial nemeth no-square odd-unit "
                "parity phase repeated short sign three two unit wrong-length zero")
    proofs = "cube fixed-prime nemeth nemeth-raw three two"
    checks.extend("examples/" + x + ".json" for x in examples.split())
    checks.extend("proofs/" + x + ".json" for x in proofs.split())
    lean = [
        "README.md", "audit.py", "lake-manifest.json", "lakefile.toml",
        "lean-toolchain", "Acceptance.lean", "MQSP.lean",
    ]
    modules = ("Angles Blocks Corners Divisors Finite Greedy Laurent Matrix NormExample "
               "Normal Peak Projection Search Word")
    lean.extend("MQSP/" + x + ".lean" for x in modules.split())
    files = {source.name: source.read_bytes()}
    for dirname, names in [("checks", checks), ("lean", lean)]:
        for name in sorted(names):
            file = HERE.parent / dirname / name
            if file.is_symlink() or not file.is_file() or file.resolve() != file:
                raise ValueError(file)
            files[f"anc/{dirname}/{name}"] = file.read_bytes()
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
    with TemporaryDirectory(prefix="projection-tex-", ignore_cleanup_errors=True) as tmp:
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
    args = ap.parse_args()
    source = HERE / "projection.tex"
    output = source.with_suffix(".pdf")
    bundle = HERE / "arxiv" / "projection.tar.gz"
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

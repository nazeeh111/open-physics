#!/usr/bin/env python3
"""Build the paper from the source archive and check its contents and log.

With --write, create the archive and PDF after two clean builds agree.
With --match, also require the existing PDF to be byte-identical.
"""

from argparse import ArgumentParser
from gzip import GzipFile
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path
import re
from subprocess import run, PIPE, STDOUT
from tarfile import TarInfo, USTAR_FORMAT, open as open_tar
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
EPOCH = 1798070400
DIAGNOSTIC = re.compile(
    r"Overfull \\[hv]box|Underfull \\[hv]box|Missing character:|"
    r"LaTeX (?:Font )?Warning:|Package .*? Warning:|Class .*? Warning:|"
    r"pdfTeX warning|destination with the same identifier|Rerun to get|^! ",
    re.MULTILINE,
)


def check_generators(files):
    """The archived observations pin the exact bytes of the eight generators."""
    engines = ("assign", "compare", "direct", "instances", "outcomes", "poly", "roots", "run")
    stamp = sha256(b"".join(files[f"anc/software/{n}.py"] for n in engines)).hexdigest()
    checked = 0
    for path, data in files.items():
        if (path.startswith("anc/results/") and path.endswith(".json")
                and not path.endswith(("/input.json", ".walk.json"))):
            if json.loads(data)["generation"]["stamp"] != stamp:
                raise ValueError(f"Generator bytes do not match {path}")
            checked += 1
    if not checked:
        raise ValueError("No grid certificates")
    print("Checked generator versions", checked)


def content(source):
    """Read explicitly named public members and validate the archive paths."""
    names = (HERE / "members.txt").read_text(encoding="utf-8").splitlines()
    files = {}
    for name in names:
        parts = name.split("/")
        if not all(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]*", p) for p in parts):
            raise ValueError(f"Bad path {name}")
        file = HERE.parent / name
        if file.resolve() != file or not file.is_file():
            raise ValueError(file)
        if name == "REPRODUCE.md":
            path = "anc/README.md"
        elif file.parent == HERE and file.suffix == ".tex":
            path = file.name
        elif (parts[0] != "paper" and
              (file.suffix in {".py", ".lean", ".json", ".md", ".csv", ".toml",
                               ".sha256", ".txt"} or name == "lean/lean-toolchain")):
            path = "anc/" + name
        else:
            raise ValueError(f"Unexpected member {name}")
        if path in files:
            raise ValueError(f"Repeated member {name}")
        data = file.read_bytes()
        if any(x in data for x in (b"/Users/", b"/var/folders/", b"/private/tmp/")):
            raise ValueError(f"Local path in {name}")
        data.decode("utf-8")
        files[path] = data
    if source.name not in files or any(f.name not in files for f in HERE.glob("*.tex")):
        raise ValueError("Missing TeX source")
    check_generators(files)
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
    with TemporaryDirectory(prefix="tradeoffs-tex-", ignore_cleanup_errors=True) as tmp:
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
        recorder = (folder / source.with_suffix(".fls").name).read_text(errors="replace")
        used = {Path(line[6:]).name for line in recorder.splitlines()
                if line.startswith("INPUT ")}
        missing = {name for name in files if name.endswith(".tex")} - used
        if missing:
            raise ValueError(f"Unused LaTeX file(s) {sorted(missing)}")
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
    source = HERE / "tradeoffs.tex"
    output = source.with_suffix(".pdf")
    bundle = HERE / "arxiv" / "tradeoffs.tar.gz"
    files = content(source)
    blob = archive(files) if args.write else bundle.read_bytes()
    fresh = readback(blob, files)
    print("Checked archive members", len(fresh), flush=True)
    pdf = clean(fresh, source)
    if args.write:
        tex = {n: d for n, d in files.items() if n.endswith(".tex")}
        if pdf != clean(tex, source):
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

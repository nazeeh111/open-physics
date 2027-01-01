"""Build each preprint from its own minimal arXiv source archive.

With --write, replace the selected archives and PDFs after two independent
builds agree. The default checks the committed sources and recompiles them.
--match also checks PDF bytes, for machines using the reference TeX stack.
"""
import argparse
import gzip
from hashlib import sha256
from io import BytesIO
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parents[1]
TEX=ROOT/"paper"
FILES=("quantum-ruler","bonds","scan","cut","revival","interval","plateau")
EPOCH=1798675200
BAD=re.compile(
    r"Overfull \\[hv]box|Underfull \\[hv]box|Missing character:|"
    r"LaTeX (?:Font )?Warning:|Package .*? Warning:|Class .*? Warning:|"
    r"pdfTeX warning|destination with the same identifier|Rerun to get|^! ",
    re.MULTILINE)


def pack(source):
    text=source.read_bytes()
    if not re.search(rb"\\documentclass(?:\[[^]]*\])?\{amsart\}",text):
        raise ValueError("expected standalone amsart source")
    out=BytesIO()
    with gzip.GzipFile(filename="",mode="wb",fileobj=out,mtime=0,compresslevel=9) as gz:
        with tarfile.open(fileobj=gz,mode="w",format=tarfile.USTAR_FORMAT) as archived:
            entry=tarfile.TarInfo(source.name)
            entry.mtime=EPOCH
            entry.mode=0o644
            entry.size=len(text)
            archived.addfile(entry,BytesIO(text))
    return out.getvalue()


def recover(blob,source):
    with tarfile.open(fileobj=BytesIO(blob),mode="r:gz") as archive:
        [entry]=archive.getmembers()
        if entry.name!=source.name or not entry.isfile():
            raise ValueError("expected a single TeX source at the archive root")
        text=archive.extractfile(entry).read()
    if text!=source.read_bytes():
        raise ArithmeticError("archive source differs from checkout")
    return text


def build(blob,source):
    text=recover(blob,source)
    # Some restricted filesystems allow unlinking the TeX products
    # but not removing the final empty directory.
    with TemporaryDirectory(prefix="article-", dir=ROOT/"build",
                            ignore_cleanup_errors=True) as tmp:
        base=Path(tmp)
        (base/source.name).write_bytes(text)
        env=os.environ.copy()
        for key in ("TEXINPUTS","BSTINPUTS","BIBINPUTS","TEXMFOUTPUT","TEXFORMATS"):
            env.pop(key,None)
        env.update(TZ="UTC",SOURCE_DATE_EPOCH=str(EPOCH),FORCE_SOURCE_DATE="1",
                   TEXMFHOME=str(base/"home"),TEXMFVAR=str(base/"tex-var"),
                   TEXMFCONFIG=str(base/"tex-config"))
        for _ in range(3):
            p=subprocess.run(["pdflatex","-no-shell-escape","-halt-on-error",
                              "-file-line-error","-interaction=nonstopmode",source.name],
                             cwd=base,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if p.returncode:
                raise RuntimeError(p.stdout[-2200:].decode(errors="replace"))
        log=(base/(source.stem+".log")).read_text(errors="replace")
        if BAD.search(log):
            raise RuntimeError("\n".join(log[m.start():m.start()+190] for m in BAD.finditer(log))[:3600])
        pdf=(base/(source.stem+".pdf")).read_bytes()
        if not pdf.startswith(b"%PDF-") or not pdf.rstrip().endswith(b"%%EOF"):
            raise ValueError("incomplete TeX output")
        pages=re.search(r"Output written on .*\((\d+) pages?,",log)
        print(source.stem,pages[1] if pages else "compiled","pages, SHA256",sha256(pdf).hexdigest(),flush=True)
        return pdf


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    flags=parser.add_mutually_exclusive_group()
    flags.add_argument("--write",action="store_true")
    flags.add_argument("--match",action="store_true")
    parser.add_argument("--only",choices=FILES)
    args=parser.parse_args()
    if not shutil.which("pdflatex"):
        parser.error("pdflatex is required for the preprint build")
    (ROOT/"build").mkdir(exist_ok=True)
    results={}
    for name in ((args.only,) if args.only else FILES):
        source=TEX/(name+".tex")
        out=ROOT/"docs"/(name+".pdf")
        dest=TEX/"arxiv"/(name+".tar.gz")
        raw=pack(source) if args.write else dest.read_bytes()
        first=build(raw,source)
        if args.write:
            if first!=build(raw,source):
                raise ArithmeticError("two clean builds differ")
            results.update({dest:raw,out:first})
        elif args.match and first!=out.read_bytes():
            raise ArithmeticError("PDF mismatch. Check TeX Live, fonts and package versions.")
        print("Source SHA256",sha256(raw).hexdigest(),flush=True)
    for path,data in results.items():
        path.parent.mkdir(exist_ok=True)
        path.write_bytes(data)
        if path.read_bytes()!=data:
            raise IOError("write mismatch")
    print("PASS source archives, clean TeX builds and diagnostics")


if __name__=="__main__":
    main()

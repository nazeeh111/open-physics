"""Rebuild the standalone Gaussian purity supplement. See README.md."""
from argparse import ArgumentParser
from gzip import GzipFile
from hashlib import sha256
from io import BytesIO
import os
from pathlib import Path
import re
import subprocess
from tarfile import open as archive, TarInfo, USTAR_FORMAT
import tempfile

from contextlib import contextmanager
import shutil
import sys

@contextmanager
def scratch(prefix):
    """Remove work files and report any directory left by the local filesystem."""
    path = Path(tempfile.mkdtemp(prefix=prefix))
    try:
        yield path
    finally:
        shutil.rmtree(path,ignore_errors=True)
        if path.exists():
            if any(not item.is_dir() for item in path.rglob("*")):
                raise OSError(f"Cannot remove temporary work files in {path}")
            print("Only empty work directories remain at",path,file=sys.stderr)



HERE = Path(__file__).resolve().parent
EPOCH = 1798588800
ANCILLARY = ("check.py","challenge.py","expected.txt","README.md")
DIAGNOSTICS = re.compile(
    r"Overfull \\[hv]box|Underfull \\[hv]box|Missing character:|"
    r"LaTeX (?:Font )?Warning:|Package .*? Warning:|Class .*? Warning:|"
    r"pdfTeX warning|destination with the same identifier|Rerun to get|^! ", re.M)


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def inputs():
    d={"purity.tex":(HERE/"purity.tex").read_bytes()}
    for name in ANCILLARY:
        d["anc/purity/"+name]=(HERE/name).read_bytes()
    for name in ("purity.json","purity.proof.json"):
        d["anc/polish/"+name]=(HERE.parent/"polish"/name).read_bytes()
    for name,data in d.items():
        data.decode("utf-8")
        check(b"/Users/" not in data and b"/private/" not in data,name)
    return d


def pack(d):
    b=BytesIO()
    with GzipFile(fileobj=b,mode="wb",mtime=0,filename="") as z:
        with archive(fileobj=z,mode="w",format=USTAR_FORMAT) as a:
            for key,data in d.items():
                t=TarInfo(key)
                t.mode=0o644
                t.mtime=EPOCH
                t.size=len(data)
                a.addfile(t,BytesIO(data))
    return b.getvalue()


def readback(blob,d):
    out={}
    with archive(fileobj=BytesIO(blob),mode="r:gz") as a:
        for f in a:
            check(f.name in d and f.name not in out and f.isfile(),f.name)
            out[f.name]=a.extractfile(f).read()
    check(out==d,"archive differs from the checkout")
    return out


def compile_pdf(d):
    with scratch("purity-paper-") as temp:
        root=Path(temp)
        for name,data in d.items():
            f=root/name
            f.parent.mkdir(exist_ok=True,parents=True)
            f.write_bytes(data)
        env=os.environ.copy()
        for key in ("TEXINPUTS","BIBINPUTS","BSTINPUTS","TEXMFOUTPUT"):
            env.pop(key,None)
        env.update(TZ="UTC",SOURCE_DATE_EPOCH=str(EPOCH),FORCE_SOURCE_DATE="1",
                   TEXMFHOME=str(root/"texmf-home"),TEXMFVAR=str(root/"texmf-var"),
                   TEXMFCONFIG=str(root/"texmf-config"))
        for _ in range(3):
            result=subprocess.run(["pdflatex","-no-shell-escape","-interaction=nonstopmode",
                                   "-halt-on-error","-file-line-error","purity.tex"],
                                  cwd=temp,env=env,stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT)
            check(result.returncode==0,result.stdout[-2000:].decode(errors="replace"))
        log=(root/"purity.log").read_text(errors="replace")
        diag=DIAGNOSTICS.search(log)
        if diag: raise ValueError(log[diag.start():diag.start()+500])
        check("Output written on purity.pdf (6 pages," in log,"unexpected pagination")
        pdf=(root/"purity.pdf").read_bytes()
        check(pdf.startswith(b"%PDF-") and pdf.rstrip().endswith(b"%%EOF"),"bad PDF")
        return pdf


def main():
    p=ArgumentParser(description=__doc__)
    group=p.add_mutually_exclusive_group()
    group.add_argument("--write",action="store_true")
    group.add_argument("--match",action="store_true")
    args=p.parse_args()
    d=inputs()
    f=HERE/"arxiv"/"purity.tar.gz"
    g=HERE/"purity.pdf"
    blob=pack(d) if args.write else f.read_bytes()
    contents=readback(blob,d)
    print("Members checked",len(contents),flush=True)
    pdf=compile_pdf(contents)
    if args.write:
        check(compile_pdf({"purity.tex":d["purity.tex"]})==pdf,
              "direct and bundled builds differ")
        f.parent.mkdir(exist_ok=True)
        f.write_bytes(blob)
        g.write_bytes(pdf)
    if args.match: check(g.read_bytes()==pdf,"PDF bytes differ")
    print("PDF",sha256(pdf).hexdigest())
    print("Bundle",sha256(blob).hexdigest())


if __name__=="__main__":
    main()

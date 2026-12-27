"""Build and check the source bundle from its own extracted members."""
import argparse
import gzip
import hashlib
from io import BytesIO
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile

CHECK=Path(__file__).resolve().parent
PAPER=CHECK.parent
TARBALL=PAPER/'arxiv'/'sparse.tar.gz'
PDF=PAPER/'sparse.pdf'
EPOCH=1798329600  # 27 December 2026, 00:00 UTC
WARN=re.compile(r'Overfull \\[hv]box|Underfull \\[hv]box|(?:Class|Package|LaTeX)[^\n]* Warning:|'
                r'Missing character:|pdfTeX warning|Rerun to get|^! ',re.MULTILINE)


def materials():
    files={p.name:p.read_bytes() for p in PAPER.glob('*.tex')}
    for name in ('run.py', 'verify.py', 'arrays.cpp', 'canonical.cpp', 'cubic.cpp',
                 'charts.py', 'families.py', 'kernel.py', 'rows.py', 'split.py',
                 'cases.json', 'eighteen.json', 'eighteen.py', 'arrays18.cpp',
                 'five.py', 'equator.py', 'damage.py', 'README.md'):
        files['anc/checks/'+name]=(CHECK/name).read_bytes()
    for name in ('extend.cpp', 'cover.cpp', 'tensor.cpp', 'interpreter.py',
                 'linear.py', 'endings.py', 'tori.py', 'guide.json', 'planes.cpp',
                 'physical.cpp', 'exterior.py', 'steps.json', 'extra.py'):
        files['anc/audit/'+name]=(PAPER/'audit'/name).read_bytes()
    if 'sparse.tex' not in files or 'anc/checks/run.py' not in files:
        raise ValueError('manuscript or verification entry missing')
    return files


def pack(files):
    stream=BytesIO()
    with gzip.GzipFile(fileobj=stream,filename='',mode='wb',mtime=0) as gz:
        with tarfile.open(fileobj=gz,mode='w',format=tarfile.USTAR_FORMAT) as out:
            for name,data in sorted(files.items()):
                item=tarfile.TarInfo(name)
                item.mtime=EPOCH
                item.mode=0o644
                item.size=len(data)
                out.addfile(item,BytesIO(data))
    return stream.getvalue()


def readback(package,files,root):
    seen=set()
    with tarfile.open(fileobj=BytesIO(package),mode='r:gz') as src:
        for f in src:
            if not f.isfile() or f.name not in files or f.name in seen:
                raise ValueError('unexpected archive entry '+f.name)
            seen.add(f.name)
            actual=src.extractfile(f).read()
            if files[f.name]!=actual:
                raise ValueError('archive mismatch at '+f.name)
            dest=root/f.name
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_bytes(actual)
    if seen!=set(files):
        raise ValueError('missing files '+repr(set(files)-seen))


def typeset(root):
    env=os.environ.copy()
    for key in ('TEXINPUTS','BIBINPUTS','BSTINPUTS','TEXMFOUTPUT'):
        env.pop(key,None)
    env.update(TZ='UTC',SOURCE_DATE_EPOCH=str(EPOCH),FORCE_SOURCE_DATE='1',
               TEXMFHOME=str(root/'texmf-home'),TEXMFVAR=str(root/'texmf-var'),
               TEXMFCONFIG=str(root/'texmf-config'))
    cmd=['pdflatex','-no-shell-escape','-halt-on-error','-interaction=nonstopmode',
         '-file-line-error','sparse.tex']
    for _ in range(3):
        status=subprocess.run(cmd,cwd=root,env=env,stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        if status.returncode:
            raise RuntimeError(status.stdout[-2800:].decode(errors='replace'))
    log=(root/'sparse.log').read_text(errors='replace')
    issues=[log[m.start():m.start()+200] for m in WARN.finditer(log)]
    if issues:
        raise RuntimeError('\n'.join(issues))
    pdf=(root/'sparse.pdf').read_bytes()
    if not pdf.startswith(b'%PDF-') or not pdf.rstrip().endswith(b'%%EOF'):
        raise ValueError('invalid PDF structure')
    print(re.search(r'Output written on sparse.pdf .*',log)[0],flush=True)
    return pdf


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true',help='replace source package and PDF')
    ap.add_argument('--match',action='store_true',help='require identical PDF bytes')
    ap.add_argument('--replay',action='store_true',help='replay the bundled mathematical checks')
    ap.add_argument('--audit',action='store_true',help='run the independent checks')
    args=ap.parse_args()
    files=materials()
    bundle=pack(files) if args.write else TARBALL.read_bytes()
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
        root=Path(tmp)
        readback(bundle,files,root)
        print('All',len(files),'archive members match.',flush=True)
        pdf=typeset(root)
        if args.match and pdf!=PDF.read_bytes():
            raise ValueError('PDF byte mismatch. Matching requires the same TeX environment.')
        for run,script in ((args.replay,'run.py'),(args.replay,'eighteen.py'),
                           (args.replay,'equator.py'),(args.audit,'../audit/extra.py'),
                           (args.audit,'verify.py'),(args.audit,'../audit/exterior.py'),
                           (args.audit,'damage.py')):
            if run:
                subprocess.run([sys.executable,'-IB',script],cwd=root/'anc'/'checks',check=True)
    if args.write:
        TARBALL.parent.mkdir(exist_ok=True)
        TARBALL.write_bytes(bundle)
        PDF.write_bytes(pdf)
    for name,data in [(TARBALL.name,bundle),(PDF.name,pdf)]:
        print(hashlib.sha256(data).hexdigest(),name)


if __name__=='__main__':
    main()

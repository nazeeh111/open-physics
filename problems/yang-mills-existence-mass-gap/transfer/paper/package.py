"""Build each plain AMS preprint directly from its self-contained source archive.

Requires Python 3.11+ and pdfLaTeX with amsart, Latin Modern, mathtools,
microtype, booktabs and hyperref. Leaves the previous PDF in place on failure.
From the project root use sh paper/build.sh or sh paper/build.sh band.
"""
from __future__ import annotations
import argparse
import hashlib
from io import BytesIO
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

root=Path(__file__).resolve().parents[1]
src=root/'paper'
out=root/'output'
def require(ok,detail):
    if not ok: raise SystemExit(detail)

def bundle(name,data):
    f=BytesIO()
    with ZipFile(f,'w') as z:
        entry=ZipInfo(name,(2026,12,31,0,0,0))
        entry.external_attr=0o100644 << 16
        entry.create_system=3
        z.writestr(entry,data,compress_type=ZIP_DEFLATED,compresslevel=9)
    return f.getvalue()

def digest(data):
    return hashlib.sha256(data).hexdigest()

def install(dest,data):
    dest.parent.mkdir(parents=True,exist_ok=True)
    tmp=dest.with_name(dest.name+'.pending')
    tmp.write_bytes(data)
    require(tmp.read_bytes()==data,f'Write mismatch for {tmp.name}')
    tmp.replace(dest)

def compile_one(name,exe,version):
    file=src/(name+'.tex')
    source=file.read_bytes()
    require(re.fullmatch('[a-zA-Z0-9_-]+',name),file.name)
    require(b'{amsart}' in source and b'hidelinks' in source,file.name)
    require(not re.search(rb'\\(?:includegraphics|input|include|color|textcolor|fancyhead|definecolor|colorbox|today)\b|/Users/|file://|colorlinks=true',source),file.name)
    require(source.count(b'\\documentclass')==1 and source.count(b'\\end{document}')==1,file.name)
    zdata=bundle(file.name,source)
    # Some managed workspaces permit removing our temporary files
    # but retain the now empty temporary directory.
    with tempfile.TemporaryDirectory(dir=root/'tmp',prefix=name+'-build-',
                                     ignore_cleanup_errors=True) as tmp:
        dest=Path(tmp)
        with ZipFile(BytesIO(zdata),'r') as z:
            require(z.testzip() is None and z.namelist()==[file.name],file.name)
            z.extract(file.name,dest)
        require((dest/file.name).read_bytes()==source, 'Source mismatch')
        env=os.environ.copy()
        for k in ('TEXINPUTS','TEXMFHOME','TEXMFOUTPUT','TEXMFVAR','TEXMFCONFIG','BIBINPUTS'):
            env.pop(k,None)
        env.update(TEXMFHOME=str(dest/'home'),TEXMFVAR=str(dest/'var'),
                   TEXMFCONFIG=str(dest/'config'),SOURCE_DATE_EPOCH="1798675200",
                   FORCE_SOURCE_DATE="1",TZ="UTC")
        last={}
        for n in range(1,6):
            proc=subprocess.run([exe,'-no-shell-escape','-recorder','-halt-on-error',
                   '-file-line-error','-interaction=nonstopmode',file.name],cwd=dest,env=env,
                   stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            require(proc.returncode==0,proc.stdout[-3000:].decode(errors='replace'))
            log=(dest/(name+'.log')).read_text(errors='replace')
            current={p.name:digest(p.read_bytes()) for p in dest.iterdir()
                     if p.suffix in ('.aux','.out','.toc','.pdf')}
            if n>=3 and last==current: break
            last=current
        else: raise SystemExit(f'Compilation failed to stabilize for {name}')
        issues=[l for l in log.splitlines() if re.search(
            r'Overfull|^! |pdfTeX warning|Rerun to get|LaTeX Error|Warning:|Missing character:',l)
                and not l.startswith('Package epstopdf Warning: Shell escape feature is not enabled.')]
        require(not issues,(name,issues))
        pages=re.search(r'Output written on .*?\.pdf \((\d+) pages?',log)
        require(pages,f'Missing page count for {name}')
        pdf=(dest/(name+'.pdf')).read_bytes()
        require(pdf.startswith(b'%PDF-') and pdf.rstrip().endswith(b'%%EOF'), name)
        require(b'/Users/' not in pdf,name)
        require(source==file.read_bytes(),f'Source changed while compiling {file.name}')
        info={'engine':version,'source':digest(source),'zip':digest(zdata),'pdf':digest(pdf),
              'pages':int(pages[1]),'passes':n,'source_members':[file.name],
              'overfull_boxes':log.count('Overfull'),'underfull_boxes':log.count('Underfull'),
              'shell_escape':False,'aux_and_pdf_stable':True}
        install(out/'pdf'/(name+'.pdf'),pdf)
        install(out/'arxiv'/(name+'.zip'),zdata)
        install(root/'evidence'/'papers'/(name+'.json'),(json.dumps(info,indent=2,sort_keys=True)+'\n').encode())
        print(f"{file.name} compiled from its archive, {pages[1]} pages, {n} passes.",flush=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('names',nargs='*',help='paper file stems, or omit to build all')
    args=parser.parse_args()
    names=sorted(p.stem for p in src.glob('*.tex'))
    exe=shutil.which('pdflatex')
    require(exe,'Put the TeX Live bin directory on PATH.')
    version=subprocess.check_output([exe,'--version'],text=True).splitlines()[0]
    (root/'tmp').mkdir(exist_ok=True)
    for name in args.names or names:
        require(name in names,f'Unknown paper {name}')
        compile_one(name,exe,version)

if __name__=='__main__':main()

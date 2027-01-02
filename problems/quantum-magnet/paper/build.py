"""Compile plain TeX sources and independently rebuild the arXiv source zips.
Run from the project root with python3 -B paper/build.py. No network or shell escape.
"""
import argparse, calendar, hashlib, json, os, re, shutil, subprocess, tempfile, zipfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
PAPER=ROOT/'paper'
SOURCES={'screening':['screening.tex'],'domains':['domains.tex','comparison.png'],
         'cooling':['cooling.tex'],'criterion':['criterion.tex'],
         'equilibrium':['equilibrium.tex'],'hierarchy':['hierarchy.tex'],
         'patterns':['patterns.tex'],'persistence':['persistence.tex'],
         'sideinfo':['sideinfo.tex']}
SOURCES.update({k:[k+'.tex'] for k in
                ('grid','rectangles','gauge','witness','formation',
                 'bursts','spins','sector','program','incidence')})

TEX=os.environ.get('PDFLATEX') or shutil.which('pdflatex')
DATE=(2026,12,31,0,0,0)
def digest(data):return hashlib.sha256(data).hexdigest()
def env():
    e=os.environ.copy()
    for name,suffix in [('TEXMFVAR','var'),('TEXMFHOME','home'),('TEXMFCONFIG','config'),('VARTEXFONTS','fonts')]:
        p=ROOT/'work'/('tex-'+suffix)
        p.mkdir(exist_ok=True,parents=True)
        e[name]=str(p)
    e.update(SOURCE_DATE_EPOCH=str(calendar.timegm(DATE)),FORCE_SOURCE_DATE='1',TZ='UTC')
    return e
def build(tmp,name,diagnose):
    for cycle in range(3):
        cmd=[TEX,'-no-shell-escape','-recorder','-interaction=nonstopmode',
             '-file-line-error','-halt-on-error',name+'.tex']
        proc=subprocess.run(cmd,cwd=tmp,env=env(),capture_output=True)
        out=proc.stdout.decode('utf8','replace')
        if proc.returncode:raise ValueError('\n'.join(out.splitlines()[-26:]))
    log=(tmp/(name+'.log')).read_text(errors='replace')
    warnings=re.findall(r'^(?:.*Warning:.*|Overfull.*|Underfull.*)(?:\n.*){0,1}',log,flags=re.M)
    # pdfTeX loads an optional EPS converter by default. No EPS assets are used.
    warnings=[w for w in warnings if not w.startswith("Package epstopdf Warning: Shell escape feature is not enabled.")]
    pages=int(re.search(r'Output written on .*\((\d+) page',log)[1])
    if warnings:
        print(name,'\n'+'\n'.join(warnings))
        if not diagnose:raise ValueError('Found warnings')
    # Guard against dependencies on local figures, macros, or an unshipped .bbl.
    for l in (tmp/(name+'.fls')).read_text().splitlines():
        if not l.startswith('INPUT '):continue
        p=Path(l[6:])
        if not p.is_absolute():p=(tmp/p).resolve()
        if p.is_relative_to(ROOT) and not p.is_relative_to(tmp) and not p.is_relative_to(ROOT/'work'/'tex-var'):
            raise ValueError('Unshipped dependency '+str(p))
    return (tmp/(name+'.pdf')).read_bytes(),pages
def bundle(name,diagnose):
    src=SOURCES[name]
    with tempfile.TemporaryDirectory(prefix='paper-',dir=ROOT/'work',ignore_cleanup_errors=True) as temp:
        home=Path(temp)
        d=home/'source';d.mkdir()
        for f in src:shutil.copyfile(PAPER/f,d/f)
        pdf,n=build(d,name,diagnose)
        if diagnose:
            (ROOT/'work'/(name+'.pdf')).write_bytes(pdf)
            shutil.copyfile(d/(name+'.log'),ROOT/'work'/(name+'.log'))
            print(name,n,'pages')
            return
        z=home/(name+'-arxiv.zip')
        with zipfile.ZipFile(z,'w') as archive:
            for f in src:
                info=zipfile.ZipInfo(f,DATE)
                info.create_system=3
                info.external_attr=0o100644<<16
                archive.writestr(info,(d/f).read_bytes(),compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
        replica=home/'unpacked';replica.mkdir()
        with zipfile.ZipFile(z) as archive:
            assert archive.namelist()==src and archive.testzip() is None
            archive.extractall(replica)
        rebuilt,n2=build(replica,name,False)
        if n2!=n or pdf!=rebuilt:raise ValueError(name+': PDF bytes differ')
        (PAPER/(name+'.pdf')).write_bytes(pdf)
        shutil.copyfile(z,ROOT/'arxiv'/z.name)
        print(name,n,'pages, archive rebuild identical')
        return {'pages':n,'clean_rebuilds_identical':True,'pdf_sha256':digest(pdf),
                'archive_sha256':digest(z.read_bytes()),'source_sha256':{f:digest((d/f).read_bytes()) for f in src}}
def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--diagnose',action='store_true',help='Test build only, save logs and proofs in work/.')
    args=parser.parse_args()
    if not TEX:parser.error('Install TeX Live with pdfLaTeX or set PDFLATEX to its executable path.')
    for d in ['work','runs','arxiv']:(ROOT/d).mkdir(exist_ok=True)
    engine=subprocess.check_output([TEX,'--version'],text=True).splitlines()[0]
    print(engine)
    result={'engine':engine,'papers':{}}
    bad=[]
    for name in SOURCES:
        try:result['papers'][name]=bundle(name,args.diagnose)
        except (ValueError,AssertionError) as e:print(name,e);bad.append(name)
    if bad:raise SystemExit('Failed: '+', '.join(bad))
    if not args.diagnose:(ROOT/'runs'/'preprints.json').write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':main()

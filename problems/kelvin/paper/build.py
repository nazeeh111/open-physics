#!/usr/bin/env python3
"""Build the AMS manuscripts and independently compile each extracted source archive."""
from pathlib import Path
import tempfile,subprocess,zipfile,sys,os,re,hashlib
from contextlib import contextmanager
base=Path(__file__).resolve().parent
root=base.parent
out=root/'output/pdf'
archive=base/'arxiv'
scratch=root/'.scratch'
for p in (out,archive,scratch):p.mkdir(exist_ok=True,parents=True)
engine=os.environ.get('PDFLATEX','pdflatex')
os.environ.update(SOURCE_DATE_EPOCH='1798761600',FORCE_SOURCE_DATE='1')
if '/' in engine:engine=str(Path(engine).resolve())
sets={
    'kelvin':('tex','Collective-stability.pdf',['kelvin','transport','finiteclusters','references']),
    'companion':('appendix','Proof-companion.pdf',['companion','models','continuum','waves','inner','strain','selection','affine','sources']),
}
for subject in ('profile','alternatives','saturation','rounding'):
    sets[subject]=('../investigations/profile','../../investigations/profile/'+subject+'.pdf',[subject])
sets['chords']=('../investigations/correlations','../../investigations/correlations/chords.pdf',['chords'])
for folder,subjects in {'profile': ['uniform', 'periodic'], 'correlations/optimized': ['minimizers', 'endpoint'], 'sampling': ['sampling']}.items():
    for subject in subjects:
        path='investigations/'+folder
        sets[subject]=('../'+path,'../../'+path+'/'+subject+'.pdf',[subject])
sets['tensor']=('../investigations/stronger','../../investigations/stronger/tensor.pdf',['tensor'])
sets['paired']=('../investigations/stronger','../../investigations/stronger/paired.pdf',['paired'])
sets['refinement']=('../investigations/refinement','../../investigations/refinement/refinement.pdf',['refinement'])
sets['robin']=('../investigations/robin','../../investigations/robin/robin.pdf',['robin'])
sets['joint']=('../investigations/stronger','../../investigations/stronger/joint.pdf',['joint'])
sets['prices']=('../investigations/stronger','../../investigations/stronger/prices.pdf',['prices'])
sets['tubes']=('../investigations/tubes','../../investigations/tubes/tubes.pdf',['tubes'])
sets['sparse']=('../investigations/sparse','../../investigations/sparse/sparse.pdf',['sparse'])
sets['barrels']=('../investigations/adjacency','../../investigations/adjacency/barrels.pdf',['barrels'])
sets['contacts']=('../investigations/adjacency','../../investigations/adjacency/contacts.pdf',['contacts'])
sets['gap']=('../investigations/gap','../../investigations/gap/gap.pdf',['gap'])
sets['rate']=('../investigations/gap','../../investigations/gap/rate.pdf',['rate'])
sets['model']=('../investigations/gap','../../investigations/gap/model.pdf',['model'])
sets['interior']=('../investigations/interior','../../investigations/interior/interior.pdf',['interior'])
sets['cubic']=('../investigations/cubic','../../investigations/cubic/cubic.pdf',['cubic'])
sets['curvature']=('../investigations/interior','../../investigations/interior/curvature.pdf',['curvature'])
sets['areas']=('../investigations/interior','../../investigations/interior/areas.pdf',['areas'])
sets['graphdual']=('../investigations/graphdual','../../investigations/graphdual/graphdual.pdf',['graphdual'])
sets['excision']=('../investigations/geogap','../../investigations/geogap/excision.pdf',['excision'])
sets['gaussian']=('../investigations/gaussian','../../investigations/gaussian/gaussian.pdf',['gaussian'])
sets['offsets']=('../investigations/offsets','../../investigations/offsets/offsets.pdf',['offsets'])
sets['wheels']=('../investigations/alternates','../../investigations/alternates/wheels.pdf',['wheels'])
sets['outside']=('../investigations/gaussian','../../investigations/gaussian/outside.pdf',['outside'])
sets['gauge']=('../investigations/interior','../../investigations/interior/gauge.pdf',['gauge'])
sets['residual']=('../investigations/offsets','../../investigations/offsets/residual.pdf',['residual'])
sets['terminal']=('../investigations/interior','../../investigations/interior/terminal.pdf',['terminal'])
sets['rearrangement']=('../investigations/invariants','../../investigations/invariants/rearrangement.pdf',['rearrangement'])
sets['nets']=('../investigations/contactnets','../../investigations/contactnets/nets.pdf',['nets'])
sets['transport']=('../investigations/transportclock','../../investigations/transportclock/transport.pdf',['transport'])
sets['quantile']=('../investigations/multiscore','../../investigations/multiscore/quantile.pdf',['quantile'])
sets['assignment']=('../investigations/assignment','../../investigations/assignment/assignment.pdf',['assignment'])
sets['radialmap']=('../investigations/transportclock','../../investigations/transportclock/radialmap.pdf',['radialmap'])
sets['rays']=('../investigations/rays','../../investigations/rays/rays.pdf',['rays'])
sets['moving']=('../investigations/rays','../../investigations/rays/moving.pdf',['moving'])
sets['integer']=('../investigations/rays','../../investigations/rays/integer.pdf',['integer'])
sets['orientation']=('../investigations/orientation','../../investigations/orientation/orientation.pdf',['orientation'])
sets['ceiling']=('../investigations/adaptive','../../investigations/adaptive/ceiling.pdf',['ceiling'])
sets['fourth']=('../investigations/interior','../../investigations/interior/fourth.pdf',['fourth'])
sets['center']=('../investigations/interior','../../investigations/interior/center.pdf',['center'])
sets['linear']=('../investigations/orientation','../../investigations/orientation/linear.pdf',['linear'])
sets['partial']=('../investigations/partialsearch','../../investigations/partialsearch/partial.pdf',['partial'])
sets['fields']=('../investigations/patchfields','../../investigations/patchfields/fields.pdf',['fields'])
def compile_in(directory,main):
    for run in range(3):
        log=directory/'build.txt'
        with log.open('wb') as stream:
            result=subprocess.run([engine,'-interaction=nonstopmode','-halt-on-error','-no-shell-escape',
                                   '-file-line-error',main+'.tex'],cwd=directory,stdout=stream,stderr=subprocess.STDOUT)
        if result.returncode:
            print(log.read_text(errors='replace')[-1600:])
            raise RuntimeError(main+' failed on pass '+str(run+1))
    transcript=(directory/(main+'.log')).read_text(errors='replace')
    # Avoid machine paths in the public output.
    pattern=r'Overfull |Undefined control|undefined (?:references|citations)|LaTeX Warning:|multiply defined|missing character|Rerun to get|Token not allowed|pdfTeX warning'
    warnings=[s for s in transcript.splitlines() if re.search(pattern,s,re.I)]
    for msg in warnings:print(msg[:300])
    if warnings:raise ValueError('Investigate '+main+' log')
    data=(directory/(main+'.pdf')).read_bytes()
    assert data.startswith(b'%PDF') and data.endswith(b'%%EOF\n')
    assert not any(x in data for x in [b'/Users/',b'/private/',b'/home/'])
    return data
@contextmanager
def build_area():
    # These directories are new and consist only of the current build.
    temp=Path(tempfile.mkdtemp(dir=scratch,prefix='typeset-'))
    try:
        yield temp
    finally:
        for path in sorted(temp.rglob('*'),key=lambda p: -len(p.parts)):
            if path.is_file() or path.is_symlink():
                path.unlink()
            elif path.is_dir():
                try:path.rmdir()
                except PermissionError:pass
        if not any(temp.iterdir()):
            try:temp.rmdir()
            except PermissionError:pass

def package(main):
    folder,target,files=sets[main]
    target=(out/target).resolve()
    assert target.is_relative_to(root)
    names=[f+'.tex' for f in files]
    source=base/folder
    inputs={f:(source/f).read_bytes() for f in names}
    assert len([x for x in files if b'\\documentclass' in inputs[x+'.tex']])==1
    for f,raw in inputs.items():
        assert not re.search(br'(/Users/|/private/|/home/|\\write18|\\shellescape|\.scratch/)',raw)
    assert set(v.decode()+'.tex' for f in inputs.values() for v in re.findall(br'\\input\{([^}]+)\}',f))==set(names[1:])
    with build_area() as temp:
        temp=Path(temp)
        work=temp/'pristine'
        work.mkdir()
        for f,raw in inputs.items():(work/f).write_bytes(raw)
        pdf=compile_in(work,main)
        path=temp/(main+'.zip')
        with zipfile.ZipFile(path,'x') as z:
            for name,raw in inputs.items():
                i=zipfile.ZipInfo(name,date_time=(2027,1,1,0,0,0))
                i.create_system=3
                i.external_attr=0o100644<<16
                z.writestr(i,raw,zipfile.ZIP_DEFLATED,compresslevel=9)
        extracted=temp/'archive'
        with zipfile.ZipFile(path) as z:
            assert set(z.namelist())==set(names) and z.testzip() is None
            z.extractall(extracted)
        for f,raw in inputs.items():assert (extracted/f).read_bytes()==raw
        pdf2=compile_in(extracted,main)
        assert pdf==pdf2,'Use pdfTeX source-date support and suppress path-dependent trailer IDs.'
        target.write_bytes(pdf)
        (archive/path.name).write_bytes(path.read_bytes())
        print(target.name,len(pdf),'bytes',len(names),'sources, archive compiled identically',
              hashlib.sha256(pdf).hexdigest(),flush=True)
if __name__=='__main__':
    if not __debug__:raise ValueError('Run with assertions enabled')
    for name in sys.argv[1:] or sets:package(name)

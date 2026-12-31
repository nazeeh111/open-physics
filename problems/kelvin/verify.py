#!/usr/bin/env python3
"""Replay from the project root. Nothing is installed and no network call is needed."""
from pathlib import Path
import os,sys,argparse,subprocess,time,difflib,hashlib
root=Path(__file__).resolve().parent
def run(script,reference=None):
    name=script.split()
    print('Checking',script,flush=True)
    p=subprocess.run([sys.executable,'-B',*name],cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if p.returncode:raise SystemExit(p.stdout)
    if reference:
        f=root/'results'/(reference+'.txt')
        wanted=f.read_text()
        if reference=='grid':
            wanted=(root/'results/grid-local.txt').read_text()+wanted
        if p.stdout!=wanted:
            changes=list(difflib.unified_diff(wanted.splitlines(),p.stdout.splitlines(),n=1))
            raise SystemExit('Unexpected transcript in '+script+'\n'+'\n'.join(changes[:18]))
    else:print(p.stdout,end='')
    return p.stdout
def evidence():
    path=root/'MANIFEST.sha256'
    if not path.exists():raise SystemExit('Generate or restore MANIFEST.sha256 to check file identities.')
    names=set()
    for s in path.read_text().splitlines():
        digest,file=s.split('  ',1)
        f=root/file
        if not f.resolve().is_relative_to(root) or file in names:raise ValueError(file)
        if hashlib.sha256(f.read_bytes()).hexdigest()!=digest:raise SystemExit('Changed file '+file)
        names.add(file)
    print('Verified file hashes for',len(names),'files',flush=True)
def main():
    if not __debug__:raise RuntimeError('All checkers require assertions')
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--hashes',action='store_true',help='Check archived file identities only')
    a.add_argument('--group',choices=['all','bounds','models','data','smooth','zone'],default='all')
    options=a.parse_args()
    if options.hashes:return evidence()
    if os.environ.get('PYTHONOPTIMIZE'):raise RuntimeError('Unset PYTHONOPTIMIZE')
    t0=time.monotonic()
    if options.group in ('all','data'):
        run('checks/ledgers.py')
        run('checks/mutations.py')
        run('checks/window.py')
        run('proofs/binary.py')
        run('proofs/proxy.py')
    if options.group in ('all','bounds'):
        run('proofs/lower.py','lower')
        run('proofs/angular.py','angular')
        run('proofs/curved.py results/fans44.json 6','curved44')
        x=run('proofs/curved.py results/fans64.json 8','curved64')
        assert '21153355973676834492 / 4000000000000000000 21153355973676840060 / 4000000000000000000' in x
        assert 21153355973676834492*100000 > 528833*4000000000000000000
        print('The exhibited partition misses 5.28833.')
    if options.group in ('all','models'):
        run('proofs/certificate.py','flat')
        run('proofs/strain.py','strain')
        run('proofs/assembly.py','assembly')
        run('proofs/laminate.py','laminate')
        run('checks/constants.py')
        run('proofs/quadratic.py','quadratic')
    if options.group in ('all','smooth'):
        print('Implications conditional on external analytic and geometry inputs.',flush=True)
        run('proofs/sector.py','sector')
        run('proofs/double.py','double')
        run('proofs/bands.py','bands')
        run('proofs/acoustic.py','acoustic')
        run('proofs/wave_constants.py','wave_constants')
        run('proofs/axis_moments.py','axis_moments')
        run('proofs/axis_interval.py','axis_interval')
        run('proofs/axis.py','axis')
        run('proofs/longitudinal.py','longitudinal')
    if options.group in ('all','smooth','zone'):
        print('Outer and inner frequency tests conditional on the inputs listed in directions.md.',flush=True)
        run('proofs/center.py','center')
        run('proofs/orbits.py','orbits')
        run('proofs/grid_boxes.py','grid_boxes')
        run('proofs/grid.py','grid')
        run('proofs/radial.py','radial')
    print('Completed',options.group,'in',round(time.monotonic()-t0,1),'seconds. Analytic proofs still require review.')
if __name__=='__main__':main()

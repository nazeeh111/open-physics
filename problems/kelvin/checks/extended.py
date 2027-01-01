"""Rerun the later arithmetic checks with their inputs, transcripts and assertions."""
import argparse
import difflib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT/'results'
LATTICE = ROOT/'investigations/lattices'


def execute(cmd, reference=None, cwd=ROOT):
    label = ' '.join(str(x) for x in cmd)
    print('Checking',label.replace(sys.executable,'python3').replace(str(ROOT),'.'),flush=True)
    run = subprocess.run(cmd,cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
    if run.returncode or run.stderr:
        raise SystemExit((run.stdout+'\n'+run.stderr)[-1800:])
    if reference is not None:
        expected = reference.read_text()
        if run.stdout != expected:
            diff = difflib.unified_diff(expected.splitlines(),run.stdout.splitlines(),n=1)
            raise SystemExit('Transcript mismatch\n'+'\n'.join(diff)[:1000])
    return run.stdout


def python(program,reference=None,cwd=ROOT,*args):
    return execute([sys.executable,'-B',program,*args],reference,cwd)


def quick():
    for name,target in [
        ('proofs/cluster.py','cluster'),
        ('investigations/correlations/verify.py','multicut-run'),
        ('investigations/correlations/sharp.py','graph-sharp'),
        ('investigations/defects/certify.py','defects-run'),
        ('investigations/sampling/spherical.py','spherepair'),
        ('investigations/sampling/animals.py','animals'),
        ('checks/bridge.py','bridge-run'),
        ('investigations/geometry/check.py','geometry-run'),
    ]:
        python(name,RESULTS/(target+'.txt'))
    python('investigations/robin/audit.py')
    python('spacing.py',LATTICE/'spacing.txt',LATTICE)
    python('forty.py',LATTICE/'forty.txt',LATTICE)
    python('check.py',None,LATTICE)
    cross=ROOT/'investigations/challengers'
    python('guard.py',None,cross)
    python('selfcheck.py',None,cross)
    python('account.py',cross/'interval-comparison.txt',cross,'certificates.txt')
    python('matched.py',cross/'matched.txt',cross,'certificates.txt','additional.txt')


def long_checks():
    cross=ROOT/'investigations/challengers'
    python('second.py',cross/'second.txt',cross)
    python('certify.py',cross/'certificates.txt',cross,'S.json.gz','ST.json.gz',
           'cross-1-1.json.gz','cross-3-3.json.gz')
    python('certify.py',cross/'additional.txt',cross,'SSST.json.gz')
    python('proofs/tilt.py',RESULTS/'tilt.txt')
    scratch = ROOT/'.scratch'
    scratch.mkdir(exist_ok=True)
    fd,name = tempfile.mkstemp(prefix='tilted-',dir=scratch)
    os.close(fd)
    try:
        execute([os.environ.get('CXX','c++'),'-std=c++17','-O3','-fsanitize=undefined',
                 '-fno-sanitize-recover=undefined','branch.cpp','-o',name],cwd=LATTICE)
        execute([name],LATTICE/'branch.txt',LATTICE)
    finally:
        Path(name).unlink(missing_ok=True)


if __name__=='__main__':
    if not __debug__ or os.environ.get('PYTHONOPTIMIZE'):
        raise SystemExit('Run with assertions enabled, PYTHONOPTIMIZE unset.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--long',action='store_true',help='Also rerun radial transport and tilt boxes')
    args = parser.parse_args()
    quick()
    if args.long:
        long_checks()
    print('Passed. These checks cover the stated calculations and supplied inputs.',flush=True)

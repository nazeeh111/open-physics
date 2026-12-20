"""Replay all proof calculations in a clean standard-library interpreter."""
from pathlib import Path
import subprocess
import sys


CHECKERS=('check','subspace','three','pair','supports','triangle','parity','stabilizers','product','gates','permgroup','orbit_rank','cyclic','five','spin5','pure','cubic','stars','planes','tomography','fivepair','erasure','neighbors','auxiliary','balanced','hiding','fourleak','transmission','recovery','recoverypure','decoder','axisfour','sixmark','rowfull','spinrank','path','forks','foursets','degree6','degree8','logical3','schmidt','relaxed','one_short','candidate')


def replay(directory,script,*args):
    program=("import runpy,sys;sys.path.insert(0,sys.argv.pop(1));"
             "sys.argv=sys.argv[1:];runpy.run_path(sys.argv[0],run_name='__main__')")
    return subprocess.run([sys.executable,'-I','-B','-u','-c',program,str(directory),
                           str(directory/(script+'.py')),*args],cwd=directory,
                          stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)


def main():
    base=Path(__file__).resolve().parent
    for name in CHECKERS:
        print('Checking',name,flush=True)
        r=replay(base,name)
        print(r.stdout,end='',flush=True)
        if r.returncode:
            raise SystemExit(r.returncode)
    for key,error in [('one','IIIIIIX'),('two','IXXIIII')]:
        r=replay(base,'one_short','--require-full',key)
        if not r.returncode or ('ValueError: nonscalar compression for '+error) not in r.stdout:
            raise ValueError('negative control failed '+key)
        print('Full-code check rejected',key,'at',error,flush=True)
    print('All partial results verified. Neither sign table is a full code.')


if __name__=='__main__':
    main()

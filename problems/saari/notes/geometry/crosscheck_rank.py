"""Independent check of the projection, sharing the exact input polynomials.

Run this file in place of check_rank_separation.py to add direct determinants,
integer pseudo-remainders and the modular slope checks. The large input
polynomials and the characteristic-zero resultant are regenerated in memory.
"""
import json
import os
from pathlib import Path
from subprocess import run,PIPE
import sys
from tempfile import TemporaryDirectory

import check_rank_separation as check
import rank_equations as eq

if not __debug__:
    raise RuntimeError("Assertions are required")


def main():
    check.check_small()
    values={k:eq.rows(getattr(eq,k)) for k in ('E','N','h','M2','H','Disc','A','B','C','F','W','S')}
    values["small"]=[eq.rows(f) for _,f in eq.equations()]
    values["bases"]=[(m,h,k,[(int(t.numerator),int(t.denominator)) for t in c],eq.rows(b))
                     for m,h,k,c,b in check.bases]
    g,l=eq.large()
    values['G'],values['L']=g,l
    values['full']=check.recover(g,l)
    res=check.check_bases(values['full'],g,l)
    values['res']=res
    assert len(res)==549
    check.separate(g,l,res)
    print('PASS all five separation tests',flush=True)

    source=Path(__file__).resolve().parent/'independent'
    with TemporaryDirectory(prefix='rank-direct-') as work:
        here=Path(work)
        (here/'polys.json').write_text(json.dumps(values))
        for name in ['fibers.py','substitution.py']:
            run([sys.executable,'-B',str(source/name)],cwd=here,check=True)
        data=run([sys.executable,'-B',str(source/'tables.py')],cwd=here,stdout=PIPE,check=True).stdout
        exe=here/'direct'
        run([os.environ.get('CXX','c++'), '-O3','-std=c++17', '-UNDEBUG',
             str(source/'projection.cpp'),'-o',str(exe)],cwd=here,check=True)
        run([str(exe)],input=data,cwd=here,check=True)


if __name__=='__main__':
    main()

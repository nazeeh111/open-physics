"""Controls for case coverage, signs, phase averaging and strictness."""
from contextlib import redirect_stdout
from copy import deepcopy
import io
import json
from pathlib import Path
import sys
import tempfile
sys.path.insert(0,str(Path(__file__).resolve().parent))
import run,pairs,third,fourth

n=0
def reject(fn,*args):
    global n
    try:
        with redirect_stdout(io.StringIO()):fn(*args)
    except (ArithmeticError,ValueError):
        n+=1
        return
    raise RuntimeError("corrupted case accepted")
def controls():
    run.require(__debug__)
    P=run.load("pairs")
    reject(run.casecheck,P[1:])
    reject(run.casecheck,P+[P[-1]])
    for q in P:
        b=deepcopy(q);b['den']+=1
        reject(pairs.check,b)
        if q['rays']:
            b=deepcopy(q);b['rays'][0][1]*=-1
            reject(pairs.check,b)
    # One changed site in either half must cancel under its diagonal phases.
    for i in range(7):
        for w in range(64):
            valid=(w&7).bit_count()==(w>>3).bit_count()
            z=w<<(6*i)
            run.require((third.ID(z)<third.LIMIT)==valid)
            run.require((fourth.key(z)>=0)==valid)
    key=fourth.key
    u,v=63<<24,63<<30
    run.require(key(u+v)==key(0) and key(u)!=key(0))
    run.require(key((1<<24)-1)==key(0) and key(63)!=key(0))
    reject(third.equality,third.Counter(),['hole',0,0,0,127,0,0,0],1)
    reject(third.quadratic,third.Counter(),'r',[[0,0,0,1]],1)
    reject(fourth.equation,fourth.Counter(),'A 7 0 0 0 0 0 0',1)
    # Neither bound can be certified by the positive constant alone.
    with tempfile.TemporaryDirectory()as tmp:
        p=Path(tmp)/'small.json'
        p.write_text(json.dumps({'constant':1,'rows':[],'tests':[]}))
        reject(third.check,p)
        reject(fourth.check,p)
    print(n,'corruptions rejected and all phase controls passed.')
if __name__=='__main__':controls()

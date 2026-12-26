"""Propose kernel-checked canonical collections for the cap forms."""
from pathlib import Path
from collections import defaultdict
from coefficient_route import (require, collect_terms, orbit, write_series, write_plan)
import json
import argparse
import sys


def key(atoms):
    return sum(1<<(4*i) for i in atoms)


def symbol(i):
    if 0<=i<9:
        return f'.p ({i%3},{i//3})'
    if 9<=i<12:
        return f'.f {i-9}'
    if 12<=i<15:
        return f'.g {i-12}'
    raise ValueError(i)


def word(t):
    return '['+', '.join(map(symbol,t))+']'


def make_list(ts):
    return '[\n  '+',\n  '.join(map(word,ts))+']'


def neg(i):
    if i<9:
        return (-i)%3 + 3*(-(i//3)%3)
    return i-(i%3)+ (-(i%3))%3


def clause(u):
    i,j,q=u
    return [i,j]+[9+v for v in q]


def label_pair(row,col):
    return key([neg(t) for t in row])+key(col)


def matrix_terms(A,words,m):
    result=[]
    for w,row in zip(words,A,strict=True):
        for t,x in zip(words,row,strict=True):
            result.append((label_pair(w,t),m*x))
        # matrixBatch uses one zero coefficient after each row.
        result.append((label_pair(w,[]),0))
    return result


def module_text(tag,words,m,terms,res):
    n=len(words)
    sh=write_series('summary',res)
    pl=write_plan('proofPlan',terms+res)
    return f"""import CQC.WeylMatrix
import CQC.Lift{tag}

set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
noncomputable section
namespace CQC.Cover.Weyl.{tag}
open CQC.Cover.Packed CQC.Cover.Packed.Gram{tag}

def names : Words := {make_list(words)}

def raw := entry {n} fullRows

{sh}
{pl}

theorem small : short names = true := by decide +kernel

theorem red : reduceOK {n} raw = true := by decide +kernel

theorem whole : proofPlan.proves (ordinary names raw {m}) summary 0 = true := by
  decide +kernel

theorem signed (u : Units) : Nonpositive u summary :=
  negative_ordinary u small red full_positive (by unfold light; decide +kernel)
    (by decide +kernel) whole

#print axioms red
#print axioms whole
#print axioms signed

end CQC.Cover.Weyl.{tag}
"""


def record(directory,tag,src,res):
    path=directory/'CQC'/('Sort'+tag+'.lean')
    path.write_text(src)
    (directory/(tag+'.json')).write_text(json.dumps(res))
    print(tag,len(res),max(abs(x).bit_length() for k,x in res),path.stat().st_size,flush=True)


def make_main(grams,directory,code,i):
    tag=code+f'Block{i}'
    data=grams.read_file(grams.HERE/'endpoints'/(code+'.gz'))
    section=(0,1,3,4)[i]
    m=100000*(1,2,2,4)[i]
    A=grams.recover(data['forms'][i],105,data['den'])
    words=list(map(clause,grams.columns(False)[section]))
    terms=matrix_terms(A,words,m)
    res=collect_terms(terms)
    # Cross-check the new encoding against the orbit convention in the paper.
    old=defaultdict(int)
    for row,keys in zip(A,grams.ordinary(False,section),strict=True):
        for x,(p,q) in zip(row,keys,strict=True):
            lab=key([*p,*(9+j for j in q)])
            old[orbit(lab)[0]]-=m*x
    require([(k,x) for k,x in sorted(old.items()) if x]==res,tag)
    src=module_text(tag,words,m,terms,res)
    record(directory,tag,src,res)


def main():
    p=argparse.ArgumentParser()
    p.add_argument('source',type=Path)
    p.add_argument('dest',type=Path)
    p.add_argument('--case',choices=['H00','H01'])
    p.add_argument('--block',type=int)
    args=p.parse_args()
    sys.path.insert(0,str(args.source.resolve()))
    import grams
    (args.dest/'CQC').mkdir(parents=True,exist_ok=True)
    for code in ([args.case] if args.case else ['H00','H01']):
        for b in ([args.block] if args.block is not None else range(4)):
            make_main(grams,args.dest,code,b)


if __name__=='__main__':
    main()

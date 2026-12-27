"""The signed matrix and centering summaries for the rectangle catalogue."""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product, combinations_with_replacement as pairs
import argparse
import json
from pathlib import Path

import grams
from coefficient_route import require, write_plan, write_series, orbit
from ordinary import clause, label_pair, make_list, word, key, matrix_terms
from localize import base_word, just_int
from rectgram import full, load, NAMES
from rectparts import profile, multiple
from rectlibrary import PRE, ROOT, OPEN

MULT=16
SECTORS=(0,1,3,4)
SCALE=(1,2,2,4)


@cache
def canonical(k):
    return orbit(k)[0]


def reduce_raw(terms):
    result=defaultdict(int)
    for k,x in terms:
        result[canonical(k)]-=x
    return sorted(result.items())


@cache
def routing(keys):
    return write_plan("plan",[(k,0) for k in keys])


def print_proof(terms):
    summary=reduce_raw(terms)
    route=routing(tuple(k for k,v in terms+summary))
    return summary,write_series("summary",summary)+"\n"+route


@cache
def centers(bounded):
    """Recover the order of the independent centering columns."""
    zero={}
    for axis in (0,1):
        for n in (1,2,3):
            for xs in pairs(range(6),n):
                if not bounded and sum(q<3 for q in xs)+(axis==0)>2:
                    continue
                for a,b in pairs(range(9),2):
                    if grams.index(a,b,xs):
                        continue
                    terms=defaultdict(int)
                    for c in range(9):
                        for j in range(3*axis,3*axis+3):
                            s=grams.weights[j]
                            d=grams.neg(grams.plus(c,s))
                            terms[grams.key((a,b,c,d),(*xs,j))]+=grams.cosine((c,d,s))
                    entry=tuple(sorted((k,v) for k,v in terms.items() if v))
                    zero.setdefault(entry,(axis,clause((a,b,xs))))
    require(tuple(zero)==grams.zero_terms(bounded),"center order")
    return list(zero.values())


def center(data,axis):
    tag=('U','V')[axis]
    cols=centers(data['id'][0]=='B')
    base=[(t,v*(MULT//2)) for (a,t),v in zip(cols,data['center'],strict=True) if a==axis]
    atom=list(base_word(grams,'T'+tag))
    terms=[(key(t)+c,v*x) for t,v in base for c,x in atom]
    entries='[\n  '+',\n  '.join(f'({word(t)}, {v})' for t,v in base)+']'
    out,detail=print_proof(terms)
    ns="Zero"+tag
    src=f"""
namespace {ns}

def front : MultisetTerms := {entries}

{detail}

theorem passed : zeroCheck front {tag} summary plan = true := by decide +kernel

theorem signed : Negative lo hi summary :=
  weaken (center_sign (b := {tag}) (by decide) passed)

#print axioms passed
#print axioms signed
end {ns}
"""
    return ns,src,out


@cache
def words_for(bounded,i):
    if i<4:
        return [clause(x) for x in grams.columns(bounded)[SECTORS[i]]]
    axis=0 if bounded and i<7 else 1
    b=(i-4)%3
    words=[clause(x) for t in range(3)
           for x in grams.columns(True)[b+3*t if axis else t+3*b] if len(x[2])==1]
    require(len(words)==90,'constraint dimension')
    return words


@cache
def shifts(axis,b):
    """Keep exactly the sectors surviving the selected character."""
    words=words_for(True,4+3*axis+b)
    offset=9+3*axis
    result=[]
    for mode in range(4):
        for i,x in enumerate(words):
            for j,y in enumerate(words):
                d=(i//30-j//30)%3
                r=(-d)%3
                pair=label_pair(x,y)
                if mode==0:
                    result.append((pair if d==0 else 0,int(d==0)))
                elif mode==1:
                    result.append((pair+key([offset+d]),1))
                elif mode==2:
                    result.append((pair+key([offset+r]*2),1))
                else:
                    result.append((pair+key([offset+(r+1)%3,offset+(r-1)%3]),1))
            result.append((0 if mode==0 else label_pair(x,[]),0))
    return result


def local_terms(axis,b,K,weights):
    layers=[*weights,2*weights[-1]]
    values=[t*x for t in layers for row in K for x in [*row,0]]
    return [(k,v*x) for (k,v),x in zip(shifts(axis,b),values,strict=True)]


def sign(data,i):
    name=data['id']
    bounded=name[0]=='B'
    words=words_for(bounded,i)
    S,T,K,bits=full(data,i)
    require(len(K)==len(words),'block width')
    ns="Form"+str(i)
    extra=""
    if i<4:
        m=MULT*SCALE[i]
        terms=matrix_terms(K,words,m)
        test="short"
        prefix="Large."
        expr=f"Large.ordinary names raw {m}"
        result="""weaken (Large.matrix_sign short_words reduction full_positive
    (by unfold Large.light;decide +kernel) (by decide +kernel) passed)"""
    else:
        ax=0 if bounded and i<7 else 1
        weights=[just_int(q*MULT) for q in profile(data,ax)]
        terms=local_terms(ax,(i-4)%3,K,weights)
        direction="Direction."+("left" if ax==0 else "right")
        a,b,c=weights
        extra=f"""
def wt : Weights := ⟨{a},{b},{c}⟩

theorem fits : wt.fits ({direction}.bound lo hi) := by
  norm_num [wt,Weights.fits,Direction.bound,lo,hi,Limit.divide,bandLimit,cents,
    {name}.x,{name}.z,{name}.e]

theorem small : wt.small := by unfold Weights.small light;decide +kernel
"""
        test="brief"
        prefix=""
        expr=f"{direction}.localForm wt names raw"
        result=f"{direction}.signed wt fits small short_words reduction full_positive passed"
    out,detail=print_proof(terms)
    src=f"""
namespace {ns}
open CQC.Cover.Packed.Gram{name}Block{i}

def names : Words := {make_list(words)}
def raw := entry {len(words)} fullRows
{extra}
{detail}

theorem short_words : {test} names = true := by decide +kernel

theorem reduction : {prefix}reduceOK {len(words)} raw = true := by decide +kernel

theorem passed : plan.proves ({expr}) summary 0 = true := by decide +kernel

theorem signed : Negative lo hi summary :=
  {result}

#print axioms reduction
#print axioms passed
#print axioms signed
end {ns}
"""
    return ns,src,out

def limits(data):
    n=data['id']
    require(all(t%10**6==0 for t in data['scales'][:2]),"hundredth grid")
    a,b=[t//10**6 for t in data['scales'][:2]]
    if n[0]=='B':
        lo=f"(bandLimit {n}.x {n}.e).divide (cents {a})"
        hi=f"(bandLimit {n}.z {n}.e).divide (cents {b})"
    else:
        lo=".unbounded"
        hi=f"(bandLimit {n}.z 0).divide (cents {b})"
    return f"""def lo : Limit := {lo}
def hi : Limit := {hi}
"""


def combine(names,a,fn):
    val=names[0]+"."+a
    for name in names[1:]:
        val="("+val+"."+fn+" "+name+"."+a+")"
    return val


def generate(dest,data):
    tag=data['id']
    require(MULT%multiple(data)==0,"denominator")
    parts=[]
    for i in range(len(data['forms'])):
        parts.append(sign(data,i))
        print(tag,'form',i,len(parts[-1][-1]),flush=True)
    for a in (0,1):
        parts.append(center(data,a))
    ns=ROOT+'.Screen'+tag
    names=[n for n,s,v in parts]
    blocks=''.join(src for n,src,r in parts)
    src=f"""import CQC.RectGram{tag}
import CQC.WeylCatalogProof
import CQC.WeylBandProof
import CQC.WeylLarge

{PRE}namespace {ns}
{OPEN}
open CQC.Cover.Boxes.Fixed

{limits(data)}
{blocks}

def screen := {combine(names,"summary","merge")}

theorem negative : Negative lo hi screen :=
  {combine(names,"signed","join")}

#print axioms negative
end {ns}
"""
    target=dest/"CQC"/("RectScreen"+tag+".lean")
    target.write_text(src)
    vals=[z for _,_,xs in parts for z in xs]
    (dest/("screen"+tag+".json")).write_text(json.dumps(vals))
    print(tag,'all',len(vals),'bytes',len(src),'routes',routing.cache_info(),flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("directory",type=Path)
    p.add_argument("dest",type=Path)
    p.add_argument("names",nargs="*")
    args=p.parse_args()
    for n in args.names or NAMES:
        generate(args.dest,load(args.directory/(n+'.gz')))

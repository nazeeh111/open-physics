"""Assemble the localizing forms and cross-check the weighted sums."""
import argparse
from pathlib import Path
import sys
from fractions import Fraction as F
from collections import defaultdict
from itertools import combinations_with_replacement as pairs, product
from ordinary import make_list, neg
from ordinary import key, clause, label_pair, record, matrix_terms
from coefficient_route import write_series, write_plan, collect_terms, orbit, require
import json

MULT = 100000


def shifted(labels,k):
    return key([*labels,*(9+i for i in k)])


def original_local(grams,A,b):
    # An independent expansion using the original list of ordered pairs.
    entries=grams.constraint(1,b)
    out=defaultdict(int)
    for row,keys in zip(A,entries,strict=True):
        for v,outputs in zip(row,keys,strict=True):
            for d,(p,q) in outputs:
                out[orbit(shifted(p,q))[0]] -= v*(680,-23681,-4165)[d]
    return sorted((k,x) for k,x in out.items() if x)


def shifted_terms(A,words):
    result=[]
    for mode in range(4):
        for i,(word,row) in enumerate(zip(words,A,strict=True)):
            for j,(col,x) in enumerate(zip(words,row,strict=True)):
                d=(i//30-j//30)%3
                r=(-d)%3
                pair=label_pair(word,col)
                if mode==0:
                    result.append((pair,680*x) if d==0 else (0,0))
                elif mode==1:
                    result.append((pair+key([12+d]),-23681*x))
                elif mode==2:
                    result.append((pair+key([12+r]*2),-4165*x))
                else:
                    result.append((pair+key([12+(r+1)%3,12+(r-1)%3]),-8330*x))
            # The projection clears the entire separating slot only in
            # the constant layer. The other rows retain their left key.
            result.append((0 if mode==0 else label_pair(word,[]),0))
    return result


def local_module(tag,words,terms,res):
    sh=write_series('summary',res)
    pl=write_plan('proofPlan',terms+res)
    return f"""import CQC.WeylInterval
import CQC.Lift{tag}

set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
noncomputable section
namespace CQC.Cover.Weyl.{tag}
open CQC.Cover.Packed CQC.Cover.Packed.Gram{tag}

def names : Words := {make_list(words)}

def raw := entry 90 fullRows

{sh}
{pl}

theorem small : brief names = true := by decide +kernel

theorem red : reduceOK 90 raw = true := by decide +kernel

theorem whole : proofPlan.proves (localForm names raw) summary 0 = true := by decide +kernel

theorem signed : Nonpositive capUnits summary :=
  negative_local small red full_positive whole

#print axioms red
#print axioms whole
#print axioms signed

end CQC.Cover.Weyl.{tag}
"""


def local(grams,directory,data,b):
    tag=data['id']+f'Block{4+b}'
    words=[clause(x) for t in range(3) for x in grams.columns(False)[b+3*t] if len(x[2])==1]
    require(len(words)==90,'local dimension')
    A=grams.recover(data['forms'][4+b],90,data['den'])
    terms=shifted_terms(A,words)
    res=collect_terms(terms)
    require(original_local(grams,A,b)==res, ('local disagreement',tag))
    record(directory,tag,local_module(tag,words,terms,res),res)


def centers(grams):
    zero={}
    for axis in (0,1):
        for n in (1,2,3):
            for xs in pairs(range(6),n):
                if sum(q<3 for q in xs) + (axis==0)>2:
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
    require(tuple(zero)==grams.zero_terms(False),'center order')
    return list(zero.values())


def just_int(v):
    require(int(v)==v,('nonintegral',v))
    return int(v)


def base_word(grams,tail):
    sets={'U':range(9,12),'V':range(12,15),'T':range(9)}
    for values in product(*(sets[c] for c in tail)):
        addresses=[x if x<9 else grams.weights[x-9] for x in values]
        left=grams.neg(grams.plus(*addresses))
        yield key([left,*values]),grams.cosine([left,*addresses])


def center_terms(grams,data):
    out=[[],[]]
    for (axis,t),v in zip(centers(grams),data['center'],strict=True):
        out[axis].append((key(t),-int(v)*MULT//2,t))
    return out


def expanded_centers(grams,data):
    out=[]
    for base,tail in zip(center_terms(grams,data),('TU','TV')):
        factors=list(base_word(grams,tail))
        out.extend((k+l,x*y) for k,x,_ in base for l,y in factors)
    return out


def weights(data):
    pieces=['U','V','UV','VU']
    amounts=[1,-1,F(-7,200),F(-7,200)]
    d=F(1,20) if data['id']=='H00' else F(0)
    out=defaultdict(F)
    for w,h in [('TUU',F(557,500)),('TVV',30),('TUV',d),('TVU',d)]:
        out[(w,False)] += h
    for a,p in zip(pieces,amounts):
        for b,q in zip(pieces,amounts):
            out['T'+a+b,False] -= F(p*q,3)
            out[a+'T'+b,False] -= F(2*p*q,3)
    out['TVV',True]+=F(3,200)
    out['VTV',True]-=F(3,200)
    arr=[]
    for (w,flag),x in out.items():
        y=x * F(9,5)**(w.count('U')+2*flag) * F(7,20)**w.count('V')
        m=just_int(F(data['den']*MULT,2)*y)
        if m:
            arr.append((w,flag,m))
    return arr


def trace_terms(grams,data):
    for w,flag,m in weights(data):
        vals=list(base_word(grams,w))
        right=[key([i,neg(i)]) for i in range(9)]
        if flag:
            right=[r+key([j,neg(j)]) for r in right for j in range(9,12)]
        yield w,flag,m,[(k+q,x*m) for k,x in vals for q in right]


def verify(grams,dest,data):
    ctr=expanded_centers(grams,data)
    parts=list(trace_terms(grams,data))
    trace=[z for w,flag,m,arr in parts for z in arr]
    original=defaultdict(int)
    grams.target(original,False,data['coefficients'],F(9,5),F(7,20),
                 F(data['den']*MULT,data['common']))
    opposite=sorted((orbit(shifted(p,q))[0],-x) for (p,q),x in original.items() if x)
    require(collect_terms(trace)==opposite,'trace disagrees with independent expansion')
    all_terms=trace+ctr
    for i in range(7):
        all_terms+=json.loads((dest/(data['id']+f'Block{i}.json')).read_bytes())
    issue=collect_terms(all_terms)
    require(not issue,('nonzero final entries',len(issue),issue[:3]))
    print(data['id'],'coefficients match',len(trace),len(ctr),len(all_terms),len(parts),
          'max target weight bits',max(abs(x).bit_length() for k,x in trace),flush=True)


def run():
    p=argparse.ArgumentParser()
    p.add_argument('source',type=Path)
    p.add_argument('dest',type=Path)
    p.add_argument('--verify-only',action='store_true')
    args=p.parse_args()
    sys.path.insert(0,str(args.source.resolve()))
    import grams
    for code in ('H00','H01'):
        data=grams.read_file(grams.HERE/'endpoints'/(code+'.gz'))
        if not args.verify_only:
            for b in range(3):
                local(grams,args.dest,data,b)
        verify(grams,args.dest,data)


if __name__=='__main__':
    run()

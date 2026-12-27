"""Convert the ten square comparisons into exact checks at unit means."""
from __future__ import annotations
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
from itertools import product
from math import lcm
import sys, argparse, json
from coefficient_route import require, collect_terms, flip, orbit, write_plan, write_series
from ordinary import key, neg, word, make_list, matrix_terms, record
from localize import base_word

DEN=2538086400000000000
SCALE=DEN*(1<<24)
MULT=4*SCALE
INDICES=(0,1,3,4)
FACTORS=(1,2,2,4)


def integral(x):
    require(int(x)==x,('nonintegral',x))
    return int(x)


def combine(*args):
    vals=defaultdict(F)
    for term in args:
        if isinstance(term,tuple):
            x,part=term
        else:
            x,part=1,term
        for k,t in part.items():
            vals[k]+=x*t
    return {k:v for k,v in vals.items() if v}


def multiply(a,b):
    vals=defaultdict(F)
    for u,x in a.items():
        for v,y in b.items():
            vals[u+v]+=x*y
    return dict(vals)


def direct(a,b):
    return {('T'+k,''):v for k,v in multiply(a,b).items()}


def sym(a,b):
    return combine((F(1,2),multiply(a,b)),(F(1,2),multiply(b,a)))


def simpson(a,b):
    results=defaultdict(F)
    for P,Q in ((a,b),(b,a)):
        for u,x in P.items():
            for v,y in Q.items():
                results['T'+u+v,'']+=x*y*F(1,6)
                results[u+'T'+v,'']+=x*y*F(1,3)
    return dict(results)


def phi(s,t,i):
    a,b={s:F(1)},{t:F(1)}
    l=1+F(i%2,40)
    g=F(87*(i//2),10000)
    c=l/3+(2-l)*g
    j=combine((F(94,1000),sym(a,b)),(F(193,1000),a),(F(204,1000),b))
    r=combine(j,(-g,a))
    return combine((2,simpson(b,sym(a,j))),(2*l,simpson(b,j)),direct(a,j),direct(j,a),
                   (2*c,simpson(b,a)),(F(-7,5),direct(j,j)),(-F(195,87)*g,direct(a,a)),
                   (F(-60,17),direct(r,r)))


def delta(s,t,i):
    return combine((F(1,2),phi(s,t,i)),(F(-1,2),phi(s,t,0)))


def correction():
    out={}
    for s,t in [('U','V'),('V','U')]:
        out['T'+s+s,'']=F(485,100)-F(1,2000)
        out[s+'T'+s,'']=F(-485,100)
        out['T'+s+s,t]=F(99,1000)
        out[s+'T'+s,t]=F(-99,1000)
    return out


def core():
    return combine((F(1,2),phi('U','V',0)),(F(1,2),phi('V','U',0)),correction())


def all_groups():
    groups={'Root':core()}
    for s,t in [('U','V'),('V','U')]:
        for i in range(1,4):
            groups[s+str(i)]=delta(s,t,i)
    return groups


def monomials(grams,desc):
    for (tail,extra),coeff in desc.items():
        m=integral(-F(MULT,2)*coeff)
        pairs=[key([i,neg(i)]) for i in range(9)]
        if extra:
            col=range(9,12) if extra=='U' else range(12,15)
            pairs=[u+key([j,neg(j)]) for u in pairs for j in col]
        terms=[(k+u,m*h) for k,h in base_word(grams,tail) for u in pairs]
        yield tail,extra,m,terms


def quad_columns(small,b):
    return [[i,j]+([a+8] if a else [])+([v+11] if v else [])
            for i,j,a,v in small.modes(INDICES[b],small.MODES)]


def matrices(small,data,tag):
    for i,block in enumerate(data[tag]):
        d,H=small.unpack(block)
        k=integral(F(4*DEN*FACTORS[i],d))
        words=quad_columns(small,i)
        A=[[x<<24 for x in row] for row in H]
        terms=matrix_terms(A,words,k)
        yield words,k,terms


def digits(k):
    return [j for j in range(15) for _ in range((k>>(4*j))&15)]


def decompose(grams,difference):
    # Apply the two centering equations before taking the four-element orbit.
    # Keep the unit coefficient and signs explicit; the kernel checks the result.
    polys=[]
    for tail in ['TU','TV']:
        terms=defaultdict(int)
        for k,t in base_word(grams,tail): terms[k]+=t
        polys.append(dict(terms))
    pivots=[key([1,1,10]),key([3,3,13])]
    require(all(poly[p]==2 for p,poly in zip(pivots,polys)),'pivot')
    out=[defaultdict(int),defaultdict(int)]
    rem=defaultdict(int)

    def consume(k,n,depth=0):
        if not n:return
        require(depth<=6,'centering depth')
        for i,(a,b) in enumerate(((1,10),(3,13))):
            if ((k>>(4*a))&15)>=2 and ((k>>(4*b))&15)>0:
                front=k-pivots[i]
                c=integral(F(-n,2))
                out[i][front]+=c
                for entry,h in polys[i].items():
                    if entry!=pivots[i]:
                        consume(front+entry,c*h,depth+1)
                return
        rem[k]+=n

    for k,t in difference.items():consume(k,t)
    bad=[(digits(k),v) for k,v in rem.items() if v]
    require(not bad,('centering discrepancy',len(bad),bad[:5]))
    return [[(k,v) for k,v in sorted(f.items()) if v] for f in out]


def symmetric(s):
    total=defaultdict(int)
    for k,x in s:
        total[orbit(k)[0]]+=x
    out=defaultdict(int)
    for k,v in total.items():
        if v:
            q=integral(F(v,4))
            for i in range(4):out[flip(k,i)]+=q
    return out


def recenter(grams,ms):
    return [[(k+j,x*y) for k,x in m for j,y in base_word(grams,tail)]
            for m,tail in zip(ms,('TU','TV'))]


def compare_original(grams,small,tag,targets):
    orig=defaultdict(int)
    small.subtract(orig,MULT,*map(int,tag))
    val=defaultdict(int)
    for pack,coef in orig.items():
        p=list(pack[:4])+[a+8 for a in pack[4:6] if a]+[b+11 for b in pack[6:] if b]
        val[key(p)]+=coef
    result=defaultdict(int)
    for k,c in targets:result[k]+=c
    # The two expansions can distribute cyclic and swapped terms differently.
    err=collect_terms(list(result.items())+[(k,-v) for k,v in val.items()])
    require(not err,('direct trace expansion disagreement',len(err),err[:3]))


def verify(grams,small,data,tag,groups,original=False):
    i,j=map(int,tag)
    direct_price=combine((F(1,2),phi('U','V',i)),(F(1,2),phi('V','U',j)),correction())
    require(direct_price==combine(core(),delta('U','V',i),delta('V','U',j)),'parameter split')
    sides=['Root']+(['U'+str(i)] if i else [])+(['V'+str(j)] if j else [])
    targets=[u for side in sides for row in groups[side] for u in row[3]]
    if original:compare_original(grams,small,tag,targets)
    g=[t for _,_,terms in matrices(small,data,tag) for t in terms if t[1]]
    # We want the positive matrix sum minus the target to equal zero.
    combo=symmetric(targets+g)
    centers=decompose(grams,combo)
    co=[t for ts in recenter(grams,centers) for t in ts]
    discrepancy=collect_terms(g+targets+co)
    require(not discrepancy,('final comparison',tag,len(discrepancy)))
    print(tag,'trace',len(targets),'matrix',len(g),'center',list(map(len,centers)),
          'bits',max(abs(n).bit_length() for k,n in co),'verified',flush=True)
    return centers


def main():
    p=argparse.ArgumentParser()
    p.add_argument('source',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('--case')
    p.add_argument('--original',action='store_true')
    a=p.parse_args()
    sys.path.insert(0,str(a.source.resolve()))
    import grams,small
    a.output.mkdir(parents=True,exist_ok=True)
    data=grams.read_file(grams.HERE/'small.gz')
    groups={tag:list(monomials(grams,v)) for tag,v in all_groups().items()}
    for tag,r in groups.items():
        print(tag,len(r),sum(len(a[-1]) for a in r),max(abs(a[2]).bit_length() for a in r),flush=True)
    for tag in ([a.case] if a.case else data):
        centers=verify(grams,small,data,tag,groups,a.original)
        (a.output/(tag+'.json')).write_text(json.dumps(centers))


if __name__=='__main__':
    main()

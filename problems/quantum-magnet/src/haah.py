"""Construct the row presentation and lift actual Haah logicals on a torus.
All arithmetic uses parity (packed Python integers), without dense matrices.
"""
from collections import Counter
from itertools import product
from math import ceil,log,tanh
import json
import random
from thermal import code,basis,ROOT,reduce_word

# Polynomial support in x,y,z with cancellation over F2.
zero=(0,0,0); x=(1,0,0); y=(0,1,0); z=(0,0,1)
def add(*xyz):return tuple(map(sum,zip(*xyz)))
def shift(S,a):return {add(s,a) for s in S}
f={zero,x,y,z}; g={zero,add(x,y),add(y,z),add(x,z)}
xyz=(1,1,1)
def expand(terms):
    out=set()
    for q,a in terms: out ^= shift(q,a)
    return out
def red(i,axis):
    """Polynomial lift of each one-step lateral relation.
    Columns in basis x^a y^b indexed by a+3b, t=xyz.
    Return t-row shift list and the two physical supports (multiplied by g and f).
    """
    a,b=i%3,i//3
    rows=set(); A=set(); B=set()
    def tog(S,item): S.symmetric_difference_update([item])
    def rem(a,b,d=0):
        if b>=2:
            # y^2+(1+x)y+x^2+x+1 = g+(x+y)f.
            pivot=add((a,b-2,0),(d,d,d))
            tog(A,pivot);tog(B,add(x,pivot));tog(B,add(y,pivot))
            for r,s in [(0,1),(1,1),(2,0),(1,0),(0,0)]: rem(a+r,b-2+s,d)
        elif a>=3:
            # x^3+x^2+x+t = xg+x^2 f.
            pivot=add((a-3,b,0),(d,d,d))
            tog(A,add(x,pivot));tog(B,add(x,x,pivot))
            rem(a-1,b,d);rem(a-2,b,d);rem(a-3,b,d+1)
        else: tog(rows,(d,a+3*b))
    if axis==0: rem(a,b+1)
    else:
        tog(B,(a,b,0))
        rem(a,b);rem(a+1,b);rem(a,b+1)
    lhs={(a,b+1,0) if axis==0 else (a,b,1)}
    for d,j in rows:tog(lhs,(j%3+d,j//3+d,d))
    assert lhs==expand([(g,t) for t in A]+[(f,t) for t in B])
    return sorted(rows),sorted(A),sorted(B)
lifts=[[red(i,axis) for i in range(6)] for axis in [0,1]]

def bits(a):
    while a:
        v=a&-a; yield v.bit_length()-1; a^=v
def apply(cols,v):
    p=0
    for i in bits(v):p^=cols[i]
    return p
def inverted(cols):
    d={}
    for j,c in enumerate(cols):
        v=1<<j
        while c:
            k=c.bit_length()-1
            if k not in d: d[k]=c,v; break
            a,b=d[k];c^=a;v^=b
        assert c
    out=[]
    for j in range(len(cols)):
        v=0; c=1<<j
        while c:
            a,b=d[c.bit_length()-1];c^=a;v^=b
        out.append(v)
    return out
def actions(L):
    n=6*L
    cols=[[sum(1<<(6*((j//6+d)%L)+k) for d,k in p[j%6][0]) for j in range(n)] for p in lifts]
    Y,Z=cols
    X=[(1<<j)^Y[j]^Z[j] for j in range(n)]
    for j in range(n):
        a=apply(Y,Z[j])
        assert a==apply(Z,Y[j])
        assert apply(X,a)==1<<((j+6)%n)
        assert 1<<j ^ apply(X,Y[j]) ^ apply(X,Z[j]) ^ a==0
    for p in cols: inverted(p)
    return cols
def powered(cols,L):
    ans=[1<<j for j in range(len(cols))]
    while L:
        if L&1: ans=[apply(cols,v) for v in ans]
        cols=[apply(cols,v) for v in cols]; L//=2
    return ans
def formula(L):
    n=6*L
    rows=[(1<<i)^v for p in actions(L) for i,v in enumerate(powered(p,L))]
    return 2*(n-len(basis(rows)))

def transfer(L,detail=False):
    """Reduce all edge columns, carrying a Pauli and a cycle witness."""
    c=code('haah',L); n=6*L; N=L**3
    X=basis(c['X']); initial=len(X); vx={}
    witness=[]; maps=[]; Y,Z=actions(L)
    def pt(pos):
        i,j,k=pos
        return (i%L*L+j%L)*L+k%L
    for j,k,axis in product(range(L),range(L),range(2)):
        src=j*L+k; dst=(j+(axis==0))%L*L+(k+(axis==1))%L
        for t,l in product(range(L),range(6)):
            rows,A,B=lifts[axis][l]
            col=(1<<(dst*n+6*t+l)) ^ ((Y,Z)[axis][6*t+l]<<(src*n))
            val=0
            for a,sites in enumerate([A,B]):
                for offset in sites:val ^= 1<<(a*N+pt(add((t,j+t,k+t),offset)))
            tag=1<<len(maps)
            if detail: maps.append((col,val))
            else:tag=0
            while col:
                h=col.bit_length()-1
                if h not in vx:
                    vx[h]=(col,val,tag);break
                r,s,u=vx[h];col^=r;val^=s;tag^=u
            if col==0:
                u=reduce_word(val,X)
                if u:
                    assert all((val&z).bit_count()%2==0 for z in c['Z'])
                    X[u.bit_length()-1]=u
                    witness.append((tag,val))
    assert len(vx)==6*N-c['k']//2
    assert len(X)-initial==len(witness)==c['k']==formula(L)
    out=dict(L=L,qubits=c['n'],k=c['k'],columns=12*N,lifted=len(witness),weights=[v.bit_count() for _,v in witness])
    if detail:
        tag,val=max(witness,key=lambda t:t[1].bit_count())
        out['trace']=route(L,tag,val,maps,[Y,Z],c)
    return out
def route(L,tag,logical,maps,actions_2,c):
    """Order the witness by off-tree updates. Trace true and auxiliary syndromes."""
    n=L*6; N=L**3; E=2*L*L; mask=(1<<n)-1
    A=actions_2
    prescribed=[tag>>(n*e)&mask for e in range(E)]
    disp=[0]*E; v=[0]*(L*L)
    def edge(e):
        j,k=divmod(e//2,L);a=e%2
        return e//2,(j+(a==0))%L*L+(k+(a==1))%L,a
    def parent(i):
        j,k=divmod(i,L)
        return 2*(i-L) if j else 2*(i-1)+1
    tree={parent(i) for i in range(1,L*L)}
    steps=[]
    def emit(e,w):
        if not w: return
        src,dst,a=edge(e)
        disp[e]^=w
        v[src]^=apply(A[a],w); v[dst]^=w
        assert sum(bool(x) for x in v)<=3
        steps.append((e,w))
    for e,w in enumerate(prescribed):
        if not w or e in tree:continue
        src,dst,a=edge(e)
        emit(e,w)
        for i in [src,dst]:
            while i:
                f0=parent(i)
                emit(f0,v[i]);i=f0//2
    assert not any(v) and disp==prescribed
    def virtual(i):
        src,l=divmod(i,n);j,k=divmod(src,L);t,l=divmod(l,6)
        return 1<<(((t+l%3)%L*L+(j+t+l//3)%L)*L+(k+t)%L)
    V=[virtual(i) for i in range(n*L*L)]
    flip=[sum(((z>>i)&1)<<j for j,z in enumerate(c['Z'])) for i in range(2*N)]
    assert all(apply(V,b)==apply(flip,p) for b,p in maps)
    phys=0; aux=0; seq=[]; syn=0
    for e,row in steps:
        for i in bits(row):
            col,val=maps[n*e+i];aux^=col
            for q in bits(val):
                phys^=1<<q;syn^=flip[q]
                seq.append([q,syn.bit_count()])
            assert syn==apply(V,aux)
    assert not aux and phys==logical and not syn
    assert reduce_word(phys,basis(c['X']))
    return dict(row_steps=len(steps),word_length=len(seq),peak=max(s for _,s in seq),weight=phys.bit_count(),
                logical=hex(phys),sequence=seq,flip_masks=[hex(f) for f in flip])
def main():
    data={'explanation':'The trace is a deterministic witness before the randomized strip construction. Its peak is not a memory time or a minimum barrier.',
          'torus':[], 'larger':[]}
    for L in range(2,9):
        row=transfer(L,detail=L in [3,4,5,6,8])
        print(L,row['k'],row.get('trace',{}).get('peak'),row.get('trace',{}).get('word_length'),flush=True)
        data['torus'].append(row)
    for L in [9,10,11,12,13,14,15,16,20,24,31,32,48,63,64,96,127,128,192,256]:
        data['larger'].append([L,formula(L)])
    # Independent row factors that yield the physical product Boltzmann factors
    # after summing the six virtual coordinates hitting each physical check.
    data['bounds']=[]
    for L in [8,16,32,64,128,256,512,1024,2048,4096,8192]:
        for beta in [0.5,1,2,3,4]:
            rho=tanh(beta/2)**(1/6)
            h=ceil(log(math_excess(L))/log(rho))
            data['bounds'].append(dict(L=L,beta=beta,height=h,one_symbol_flip=(1-rho)/2))
    (ROOT/'runs'/'haah.json').write_text(json.dumps(data,indent=1)+'\n')
def math_excess(L):return math_expm1(log(1.5)/(6*L))
from math import expm1 as math_expm1
if __name__=='__main__':main()

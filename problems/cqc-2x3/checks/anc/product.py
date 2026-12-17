#!/usr/bin/env python3
"""A rational verification of the diagonal and circulant covariance inequality.

This script reconstructs the coefficient matrix from Weyl traces, and expands
a separate certificate of three rational Hermitian matrices.  See the proof
for the correspondence. The target inequality is from the Omega Institute's
trureturing PR 33850. The Gram matrices are new solutions of the coefficient
equations on the same polynomial spaces.
"""
from collections import defaultdict
from itertools import combinations_with_replacement, product
from pathlib import Path
from math import gcd
import json

# Complex integers are (a,b) = a + i sqrt(3) b.
def require(p,why):
    if not p:
        raise ValueError(why)

def bar(u):
    return u[0], -u[1]

def mul(u,v):
    x,y = u
    a,b = v
    return x*a-3*y*b, x*b+y*a

def psd(block):
    """Exact elimination by a positive pivot, with common factors removed."""
    zero=(0,0)
    rank=0
    while block:
        m=len(block)
        require(all(block[i][j]==bar(block[j][i]) for i,j in product(range(m),repeat=2)),
                'Hermitian test')
        pivot=block[0][0][0]
        require(pivot>=0,'negative pivot')
        if pivot==0:
            require(all(x==zero for x in block[0]),'nonzero row at a zero pivot')
            block=[row[1:] for row in block[1:]]
            continue
        rank+=1
        a=[]
        g=0
        for row in block[1:]:
            s=[]
            for j,(x,y) in enumerate(row[1:],1):
                u,v=mul(row[0],block[0][j])
                s.append((pivot*x-u,pivot*y-v))
                g=gcd(g,*s[-1])
            a.append(s)
        block=[[(x//g,y//g) for x,y in row] for row in a] if g>1 else a
    return rank

def read_block(data):
    den,*rows=data
    require(type(den) is int and den>0 and len(rows)==20,'Gram shape')
    block=[]
    for i,row in enumerate(rows):
        require(len(row)==2*(20-i) and all(type(n) is int for n in row),'row shape')
        block.append([bar(r[i]) for r in block]+list(zip(row[0::2],row[1::2])))
    return den,block

# Weyl coordinates i = 3a+b, where W(a,b) = omega^(2ab) X^a Z^b.
Z3=range(9)
TEST=(1,2,3,6)
def plus(i,j):
    return 3*((i//3+j//3)%3)+(i+j)%3

def neg(i):
    a,b=divmod(i,3)
    return 3*((-a)%3)+(-b)%3

def tr2(*word):
    """Twice the trace of a product of Weyl matrices."""
    a=b=f=0
    for w in word:
        i,j=divmod(w,3)
        f+=2*(b*i-a*j)
        a+=i
        b+=j
    if a%3 or b%3:
        return 0,0
    return [(6,0),(-3,3),(-3,-3)][f%3]

def accumulate(data,key,z,weight=1):
    x,y=data[key]
    data[key]=x+weight*z[0],y+weight*z[1]

def target():
    """Coefficients of the matrix of quartics, multiplied by 32."""
    out=defaultdict(lambda:(0,0))
    for a,b in product(TEST,repeat=2):
        # 8 times the four respective multipliers.
        l,r,h,u=(12,12,-16,-8) if (a<3)==(b<3) else (10,-2,8,-16)
        for i,j in product(Z3,repeat=2):
            s,t=tr2(i,j),tr2(i,j,neg(a))
            if s==t==(0,0):
                continue
            for k,m in product(Z3,repeat=2):
                key=(a,b,*sorted((i,j,k,m)))
                if s!=(0,0):
                    accumulate(out,key,mul(s,tr2(k,m,neg(a),b)),l)
                    accumulate(out,key,mul(s,tr2(k,m,b,neg(a))),r)
                    accumulate(out,key,mul(s,tr2(k,neg(a),m,b)),h)
                if t!=(0,0):
                    accumulate(out,key,mul(t,tr2(k,m,b)),u)
    return out

def basis(w):
    return [(i,j,a) for i,j in combinations_with_replacement(Z3,2) for a in TEST
            if plus(plus(i,j),a)==w]

def transport(w):
    """A signed coordinate permutation taking 0,1,4 respectively to w."""
    i,j=divmod(w,3)
    if not i and not j:
        return 0,1,lambda x:x
    if not i:
        return 1,j,lambda x:3*(x//3)+(j*(x%3))%3
    if not j:
        return 1,-i,lambda x:3*((i*(x%3))%3)+x//3
    return 4,i*j,lambda x:3*((i*(x//3))%3)+(j*(x%3))%3

def expand(grams):
    den=1
    for d,_ in grams.values():
        den=den*d//gcd(den,d)
    out=defaultdict(lambda:(0,0))
    for w in Z3:
        root,orientation,p=transport(w)
        div,block=grams[root]
        v=[(*sorted((p(i),p(j))),p(a)) for i,j,a in basis(root)]
        require(len(v)==20 and sorted(v)==basis(w),'monomial transport')
        for r,(i,j,a) in enumerate(v):
            for s,(k,m,b) in enumerate(v):
                key=(a,b,*sorted((neg(i),neg(j),k,m)))
                y=block[r][s]
                accumulate(out,key,bar(y) if orientation%3==2 else y,32*(den//div))
    return den,out

def verify(path=Path(__file__).with_name('gram.json')):
    source=json.loads(path.read_text())
    require(len(source)==3,'three representative blocks required')
    blocks={w:read_block(t) for w,t in zip((0,1,4),source)}
    ranks=[psd(b) for _,b in blocks.values()]
    require(ranks==[11,12,13],'unexpected Gram ranks')
    d,g=expand(blocks)
    t=target()
    keys={(a,b,*mon) for a,b in product(TEST,repeat=2)
          for mon in combinations_with_replacement(Z3,4)}
    require(len(keys)==7920 and (set(g)|set(t))<=keys,'polynomial degrees')
    for k in keys:
        x,y=t[k]
        require(g[k]==(d*x,d*y),f'coefficient mismatch at {k}')
    print('Three positive semidefinite representatives of ranks',ranks)
    print(len(keys),'complex coefficients including zeros verified in nine blocks.')

if __name__=='__main__':
    verify()

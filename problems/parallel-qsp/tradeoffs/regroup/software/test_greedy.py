"""Exact checks of greedy simultaneous strip grouping and its witnesses.

Run python3 -BSO test_greedy.py with the companion module on the path.
The arithmetic checks remain active under optimized Python.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations
from math import prod
from random import Random
import strip_partition as strip

stats=Counter()
rng=Random(22981)

def ok(test):
    if not test:raise ArithmeticError('independent check failed')

def exact_ratios(roots,d):
    if type(d)!=int or d<2 or not roots or len(roots)%d:
        raise ValueError('invalid dimensions')
    R=[]
    for z in roots:
        if (not isinstance(z,(tuple,list)) or len(z)!=3 or any(type(t)!=int for t in z)
            or z[2]<=0 or z[2]**2<2*z[0]**2):
            raise ValueError('invalid root or root outside strip')
        a,b,c=z
        R.append(F((a-c)**2+b*b,(a+c)**2+b*b))
    return R

def envelope(d,q,p):
    # Compute via the nearest integer to n/2 of residue p, independent of parity.
    n=d*q
    i=d*(q//2)+p
    f=max(i,n-i)
    ok(max(i,n-i)==min(max(j,n-j) for j in range(p,n,d)))
    return F(q*p*(d-p),f),i

def run_integer(weights,d,tag,order=None):
    n=len(weights)
    q=n//d
    H=max(map(abs,weights))
    total=sum(weights)
    word=sorted(weights,reverse=True)
    mid=d*(q//2)
    charges=[0]*d
    radius=max(n*word[0]-total,total-n*word[-1])
    for j in (range(q) if order is None else order):
        ix=sorted(range(d),key=charges.__getitem__)
        for i,w in zip(ix,word[d*j:d*(j+1)]):charges[i]+=w
    charges.sort()
    for p in range(1,d//2+1):
        num=q*p*(d-p)
        i=mid+p
        den=max(i,n-i)
        K=max(0,sum(charges[-p:])-max(0,total),-sum(charges[:p])+min(0,total))
        ok(K*n*den<=max(0,radius*num-p*q*abs(total)*den))
        ok(radius<=n*H+abs(total))
        if H and K*den==H*num and q>=2:
            ok(total==0)
            left=(n-i)*H
            right=-i*H
            ok(all(den*w==(left if j<i else right) for j,w in enumerate(word)) or
               all(den*w==(-right if j<n-i else -left) for j,w in enumerate(word)))
            stats['equality lists verified']+=1
        stats[tag]+=1

def vertices():
    for d in range(2,15):
        for q in range(1,9):
            n=d*q
            if n%2==0:run_integer([1]*(n//2)+[-1]*(n//2),d,'face-vertex sizes')
            for i in range((n+1)//2):
                for j in range(n//2+1,n+1):
                    run_integer([j-i]*i+[n-i-j]*(j-i)+[i-j]*(n-j),d,'face-vertex sizes')
            for p in range(1,d//2+1):
                E,i=envelope(d,q,p)
                ok(E==F(2*q*p*(d-p),n+(d-2*p if q%2 else 2*p)))
                run_integer([n-i]*i+[-i]*(n-i),d,'two-value witness sizes')
    for d in range(2,9):
        for q in range(1,7):
            if d*q>16:continue
            for words in combinations_with_replacement(range(-2,3),d*q):
                run_integer(words,d,'small-list sizes')
                if q<=4 and d*q<=12:
                    for order in permutations(range(q)):run_integer(words,d,'permuted row sizes',order)

def set_partitions(n):
    v=[]
    def visit(i):
        if i==n:
            yield tuple(tuple(g) for g in v)
            return
        for g in v:
            g.append(i)
            yield from visit(i+1)
            g.pop()
        v.append([i])
        yield from visit(i+1)
        v.pop()
    yield from visit(0)

def exact_layouts(roots,d):
    n=len(roots)
    q=n//d
    R=exact_ratios(roots,d)
    Q=max(max(R),1/min(R))
    T=max(prod(R),1/prod(R))
    radius=max(max(R)**n/prod(R),prod(R)/min(R)**n)
    if rng.randrange(2):
        order=list(range(q))
        rng.shuffle(order)
        parts=strip.assign_strip(roots,d,order)
    else:
        parts=strip.assign_strip(roots,d)
    ok(sorted(i for g in parts for i in g)==list(range(n)))
    ok(all(len(g)==q for g in parts))
    # Independent binary and multigroup scores using integer endpoint products.
    vals=[tuple(prod((roots[i][0]+s*roots[i][2])**2+roots[i][1]**2 for i in g)
                for s in (-1,1)) for g in parts]
    den=max(prod(col) for col in zip(*vals))
    def score(layout):
        num=prod(max(prod(vals[i][e] for i in g) for e in (0,1)) for g in layout)
        return F(num,den)
    scores=[]
    for p in range(1,d//2+1):
        K=max(score([S,tuple(i for i in range(d) if i not in S)])
              for S in combinations(range(d),p))
        scores.append(K)
        E,i=envelope(d,q,p)
        a,b=E.numerator,E.denominator
        ok(K**b<=Q**a)
        if K>1:
            ok(K**(b*n)*T**(p*q*b)<=radius**a)
        stats['direct binary costs']+=1
    ok(scores==strip.squared_binary(roots,parts))
    by_type={}
    for sets in set_partitions(d):
        key=tuple(sorted(map(len,sets)))
        by_type[key]=max(by_type.get(key,0),score(sets))
        stats['all grouped deals']+=1
    for sizes,price in by_type.items():
        ok(strip.regroup_worst(roots,parts,[sizes])==price)
        stats['group size profiles']+=1
    keys=list(by_type)
    for _ in range(8):
        allowed=rng.sample(keys,rng.randint(1,len(keys)))
        ok(strip.regroup_worst(roots,parts,allowed)==max(by_type[k] for k in allowed))
        cost,idx,deal=strip.regroup_certificate(roots,parts,[iter(v) for v in allowed])
        ok(cost==score(deal)==max(by_type[k] for k in allowed))
        ok(tuple(map(len,deal))==allowed[idx] and
           sorted(i for g in deal for i in g)==list(range(d)))
        stats['group collections and emitted witnesses']+=1

def exact_inputs():
    grid=[(-70,0,99),(70,0,99),(1,0,2),(0,0,1),(1,10**20,2),(-1,-1,3)]
    for d in range(2,8):
        for q in range(1,6):
            exact_layouts([rng.choice(grid) for _ in range(d*q)],d)
            exact_layouts([(0,b,1) for b in range(d*q)],d)
    for d in range(2,7):
        for q in range(1,6):
            for p in range(1,d//2+1):
                E,i=envelope(d,q,p)
                n=d*q
                base=F(100*n+1,100*n)
                def site(t):
                    u=base**t
                    x=(1-u)/(1+u)
                    return x.numerator,0,x.denominator
                roots=[site(n-i)]*i+[site(-i)]*(n-i)
                M=max(i,n-i)
                ok((2*M*E).denominator==1)
                for order in (range(q),reversed(range(q))):
                    deal=strip.assign_strip(roots,d,order)
                    ok(strip.squared_binary(roots,deal)[p-1]==base**int(2*M*E))
                    stats['physical sharpness tests']+=1

def rejection():
    for roots,d in [([(29,0,41)]*2,2),([(1,0,1)]*2,2),([(1,0,-1)]*2,2),
                    ([(0,0,1)]*3,2),([(0,0,1)]*4,True),([],2)]:
        try:strip.assign_strip(roots,d)
        except ValueError:stats['invalid input rejected']+=1
        else:ok(False)
    roots=[(0,0,1)]*4
    groups=[[0,1],[2,3]]
    for order in [[1],[1,1],[0,True],[2,1]]:
        try:strip.assign_strip(roots,2,order)
        except ValueError:stats['invalid row orders rejected']+=1
        else:ok(False)
    for sizes in [[],[[0,2]],[[1]],[[1,True]],[[-1,3]]]:
        try:strip.regroup_worst(roots,groups,sizes)
        except ValueError:stats['invalid groupings rejected']+=1
        else:ok(False)
    for packets in [[[0,0],[1,2]],[[0,1],[2,True]],[[0,1,2],[3]]]:
        try:strip.squared_binary(roots,packets)
        except ValueError:stats['invalid labels rejected']+=1
        else:ok(False)

def convex_bound():
    for d in range(2,10):
        for q in range(2,8):
            n=d*q
            for a in range((n+1)//2):
                for b in range(n//2+1,n+1):
                    den=2*(b-a)
                    for row in set([a//d,b//d]):
                        g=[0]*d
                        for k,y in ((a,2*b-n),(b,n-2*a)):
                            if row*d<k<(row+1)*d:
                                g[k-row*d]+=y
                        t=sum(g)
                        if 2*t<=den:continue
                        for p in range(1,d//2+1):
                            num=sum(max(den-t,sum(g[i:j])) for
                                    i in range(1,p+1) for j in range(p+1,d+1))
                            h2=d-2*p if q%2 else 2*p
                            ok(num*(n+h2)<=n*p*(d-p)*den)
                            if num*(n+h2)==n*p*(d-p)*den:
                                ok((b==n and a==row*d+p and n-2*a==h2)
                                   or (a==0 and b==row*d+p and 2*b-n==h2))
                                stats['mixed equality supports']+=1
                            stats['convex vertex bounds']+=1

if __name__=='__main__':
    convex_bound()
    vertices()
    exact_inputs()
    rejection()
    for name,count in stats.items():
        print(name,count)
    # A strict per-input gap at degree three.
    roots=[(-1,0,3)]*2+[(0,0,1)]*3+[(3,0,5)]
    for order in permutations(range(3)):
        packets=strip.assign_strip(roots,2,order)
        ok(strip.squared_binary(roots,packets)==[4])
    ok(strip.squared_binary(roots,[[0,1,5],[2,3,4]])==[1])

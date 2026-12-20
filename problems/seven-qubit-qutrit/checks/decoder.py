"""Three copies of an arbitrary channel from three qubits to a qutrit."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import permutations, product
import json
from math import comb, prod
from pathlib import Path

from three import check


def supports(a):
    return ((), (1,2), (0,2), (0,1), (0,1,2), (0,1,2))[a]


def canonical(w):
    if w.count(4) % 2:
        return None
    if any(not set(supports(a)).issubset(supports(w[0])) for a in w):
        return None
    orbit=[]
    for g in permutations((1,2,3)):
        u=tuple(g[i-1] if 1<=i<=3 else i for i in w)
        orbit.append((u[0],*sorted(u[1:])))
    return min(orbit)


WORDS={w:canonical(w) for w in product(range(6),range(5),range(5),range(5))}
KEYS=set(WORDS.values())-{None}
ZERO=(0,0,0,0)
GOAL=(1,1,1,1)


def matrix(d,a,x,y):
    one=int(x==y)
    pairs=[]
    for i in range(3):
        z=list(y)
        j,k=sorted({0,1,2}-{i})
        z[j],z[k]=z[k],z[j]
        pairs.append(int(x==tuple(z)))
    u=int(x==(y[1],y[2],y[0]))
    v=int(x==(y[2],y[0],y[1]))
    if a==0:
        return one
    if a<=3:
        return d*pairs[a-1]-one
    if a==4:
        return u-v
    return d*d*(u+v)-2*d*sum(pairs)+4*one


def vectors(d,flip,t):
    if t==0:
        if flip:
            return [{(i,i,0):1 for i in range(d)},
                    {(i,0,i):1 for i in range(d)}]
        return [{(0,0,1):1,(0,1,0):-1},{(0,0,1):1,(1,0,0):-1}]
    if t==1:
        return [{(0,1,1) if flip else (0,0,0):1}]
    check(d==3 and t==2,'local list')
    if flip:
        return [{(0,1,2):1,(0,2,1):-1}]
    return [{g:(-1)**sum(g[i]>g[j] for i in range(3) for j in range(i+1,3))
             for g in permutations(range(3))}]


@cache
def local(d,mode,t,a):
    def entry(x,y):
        if mode:
            x,y=(y[0],x[1],x[2]),(x[0],y[1],y[2])
        if mode==2:
            y=(y[1],y[0],y[2])
        return matrix(d,a,x,y)
    v=vectors(d,mode!=0,t)
    return [[sum(c*b*entry(x,y) for x,c in r.items() for y,b in s.items())
             for s in v] for r in v]


def probe(tag,z):
    if tag==[-1]:
        check(z==[1],'spectrum vector')
        ans=Counter({ZERO:58})
        for j in range(4):
            ans[(1,)+(0,)*(3-j)+(1,)*j]-=64*comb(3,j)*3**j
        return ans
    mode,*labels=tag
    check(mode in (0,1,2) and len(labels)==4,'channel test')
    dims=(3,2,2,2)
    basis=list(product(*(range(len(vectors(d,mode!=0,t))) for d,t in zip(dims,labels))))
    check(len(z)==len(basis) and all(type(i) is int for i in z),'channel vector')
    coeff=[(w,b) for w,b in zip(z,basis) if w]
    row=Counter()
    for word,key in WORDS.items():
        if key is None:
            continue
        m=[local(d,mode,t,a) for d,t,a in zip(dims,labels,word)]
        row[key]+=sum(u*v*prod(c[i][j] for c,i,j in zip(m,x,y))
                      for u,x in coeff for v,y in coeff)
    return row


def verify(data):
    check(len(KEYS)==19 and sum(v is not None for v in WORDS.values())==150,
          'channel moments')
    acc=Counter({GOAL:64})
    for tag,z,c in data:
        f=Fraction(c)
        check(f>0,'decoder multiplier')
        for k,v in probe(tag,z).items():
            acc[k]+=f*v
    check(set(acc)<=KEYS and all(acc[k]==0 for k in KEYS-{ZERO}),
          'decoder cancellation')
    check(0<acc[ZERO]<Fraction(1487,1000),'decoder bound')
    print('19 moments,',len(data),'positive tests, upper',acc[ZERO],flush=True)
    return acc[ZERO]


if __name__=='__main__':
    verify(json.loads(Path(__file__).with_suffix('.json').read_text()))

"""Exact verifier for intersections with two-dimensional stabilizer spaces.

A word in the loop table is a sequence of local complementations (0..6)
and adjacent swaps (7..12). Each word must restore its own labelled graph.
Coefficient checks below work directly with signed matrix entries.
"""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

from check import decode, load, products, require


def loop(G,x,moves):
    for n in moves:
        require(type(n) is int and 0<=n<=12,'loop generator')
        if n<7:
            neighbors=G[n]
            if x&(1<<n):
                x^=neighbors
            H=list(G)
            for i,j in combinations(range(7),2):
                if (neighbors>>i)&(neighbors>>j)&1:
                    H[i]^=1<<j
                    H[j]^=1<<i
            G=tuple(H)
        else:
            i=n-7
            def exchange(a):
                return a^(3<<i) if (a^(a>>1))&(1<<i) else a
            H=list(map(exchange,G))
            H[i],H[i+1]=H[i+1],H[i]
            G=tuple(H)
            x=exchange(x)
    return G,x


def cover(G,reps,loops):
    seen=set()
    moves=[]
    for word in loops:
        images=[]
        for j in range(7):
            H,z=loop(G,1<<j,word)
            require(H==G,'loop endpoint')
            images.append(z)
        moves.append(images)
    for b in reps:
        require(0<b<128,'reference line')
        reached={b}
        queue=[b]
        for x in queue:
            for action in moves:
                y=0
                for j,t in enumerate(action):
                    if (x>>j)&1:
                        y^=t
                if y not in reached:
                    reached.add(y)
                    queue.append(y)
        require(not (reached&seen),'overlapping line classes')
        seen.update(reached)
    require(seen==set(range(1,128)),'incomplete line coverage')


def parity(a):
    return (-1)**a.bit_count()


def coordinates(operators,b):
    small=lambda x:min(x,x^b)
    images={x:set() for x in range(128) if small(x)==x}
    for s,t in operators|{(0,0)}:
        f=small(s)
        images[f].add((s^f,parity(t&b)))
    # For each physical label store (reduced row, degree in z, exponent
    # of z_1, sign), where z is the conjugate of the logical two-vector.
    C={}
    for f,L in images.items():
        if not L:
            for x in (f,f^b):
                C[x]=(x,0,0,1)
        if len(L)==1:
            shift,second=next(iter(L))
            C[f^shift]=(f,1,1,-1)
            C[f^shift^b]=(f,1,0,second)
    return C


def verify_case(operators,b,steps):
    C=coordinates(operators,b)
    degree={i:d for i,d,_,_ in C.values()}
    alive=set(combinations(sorted(degree),2))
    count=0
    for mode,D,terms in steps:
        require(mode in ('dom','diag') and type(D) is int and D>=1,'test type')
        products=Counter()
        # Expand the lifted coordinates of a physical minor, deleting
        # previously proved zero minors before forming any products.
        def entry(x,y,t):
            if x not in C or y not in C:
                return None
            i,_,v,a=C[x]
            j,_,w,c=C[y]
            val=a*c
            if i>j:
                i,j=j,i
                val=-val
            if (i,j) not in alive:
                return None
            return ((i,j),v+w+t),val

        def add(left,right,value):
            if left is None or right is None:
                return
            (u,s),(v,t)=left,right
            products[min(u,v),max(u,v)]+=value*s*t

        for data in terms:
            require(len(data)==7 and all(type(t) is int for t in data),'integer record')
            s,t,a,c,i,j,m=data
            require((s,t) in operators and a in C and c in C and
                    0<=i<D and 0<=j<D,'minor record')
            for x in C:
                for k in (0,1):
                    add(entry(x^s,a,i+k),entry(x,c,j+k),m*parity(x&t))
                    if s==b:
                        add(entry(x,a,i+k),entry(x,c,j+1-k),-m*(parity(b&t) if k else 1))
        count+=len(terms)
        exponents={(p,j) for p in alive for j in range(D+1+degree[p[0]]+degree[p[1]])}
        bounds=Counter()
        for (u,v),weight in products.items():
            require(u in exponents and v in exponents,'tensor index')
            if u==v:
                bounds[u]+=2*weight
            else:
                bounds[u]-=abs(weight)
                bounds[v]-=abs(weight)
                if mode=='diag':
                    require(weight==0,'nondiagonal term')
        require(all(bounds[x]>=0 for x in exponents),'negative row bound')
        forced={k for k,j in exponents if bounds[k,j]>0}
        require(forced,'no progress')
        alive-=forced
    require(not alive,('uncertified minors',b,len(alive)))
    return count


def verify():
    raw=json.loads(Path(__file__).with_name('subspace.json').read_text())
    require(set(map(int,raw))==set(load()),'graph roots')
    for g,witness in raw.items():
        G=decode(int(g))
        O=products(G)
        require(len(O)==210 and all(s for s,t in O),'low shift')
        cases={int(k):v for k,v in witness['cases'].items()}
        cover(G,cases,witness['loops'])
        total=sum(verify_case(O,b,data) for b,data in cases.items())
        print('Graph',g,'lines',len(cases),'cover 127, steps',
              sum(map(len,cases.values())),'terms',total,flush=True)


if __name__=='__main__':
    verify()

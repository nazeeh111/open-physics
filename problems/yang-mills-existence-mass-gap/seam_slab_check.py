"""Exact seam comparisons and finite trace controls, standard library only."""
from fractions import Fraction as Q
from itertools import product
from math import prod

def mul(a,b):
    return tuple(tuple(sum(u*v for u,v in zip(row,col))
        for col in zip(*b)) for row in a)
def trace_power(a,k):
    p=((1,0),(0,1))
    for _ in range(k):
        p=mul(p,a)
    return p[0][0]+p[1][1]

def trace_weights():
    # K has constant row sum 1 and two positive eigenvalues.
    tests=omissions=0
    for t,n,k in product((4,6,9),(1,2,3),(1,2,3)):
        if 2*n*k>12:
            continue
        base=((t-1,1),(1,t-1))
        def factor(block):
            return 2**(sum(block) + sum(x!=y for x,y in zip(block,block[1:])))
        def integral(i,j):
            def entry(word):
                return prod(base[x][y] for x,y in zip(word,word[1:]))*factor(word)
            return sum(entry((i,)+u+(j,)) for u in product((0,1),repeat=n-1))
        tilted=tuple(tuple(integral(i,j) for j in range(2)) for i in range(2))
        raw=full=odd2=even2=single=0
        for word in product((0,1),repeat=2*n*k):
            w=word+(word[0],)
            b=prod(base[x][y] for x,y in zip(w,w[1:]))
            nodes=[factor(w[j:j+n+1]) for j in range(0,2*n*k,n)]
            u=prod(nodes[::2])
            v=prod(nodes[1::2])
            raw+=b
            full+=b*u*v
            single+=b*u*v//2**sum(w[j] for j in range(0,2*n*k,n))
            odd2+=b*u*u
            even2+=b*v*v
        assert full==trace_power(tilted,2*k)
        assert raw==trace_power(base,2*n*k)
        assert full*full<=odd2*even2
        omissions+=single!=full
        tests+=1
    assert omissions==tests
    return tests,omissions

def cover_charge():
    n=0
    for p in range(1,8):
        for j in range(1,10):
            q=4**j
            a=Q(1,q*q)
            # m_1/N=a^2, m_s/N=a s^2 sqrt(s/q).
            charges=[]
            for i in range(j+1):
                s=4**i
                charges.append(a*a if i==0 else a*Q(2**i,2**j))
                assert sum(charges) <= a*a+2*a*Q(2**i,2**j)
                expected=a*Q(2**i,2**j)/(s*s)
                assert expected==a*a*Q(8**j,8**i)
                assert p*expected>=p*a*a
                n+=1
    return n

def averaging():
    n=0
    for k in range(1,8):
        for rho in (Q(1,7),Q(2,3),Q(7,8)):
            # Dependent indicators: first B of k entries are active.
            # P(B=i)=(1-rho)*rho^i, with the final mass rho^k.
            law=[(1-rho)*rho**i for i in range(k)]+[rho**k]
            assert sum(law)==1
            for mask in range(1<<k):
                S=[j for j in range(k) if (mask>>j)&1]
                z=sum(w for i,w in enumerate(law) if all(j<i for j in S))
                assert z<=rho**len(S)
            for v in (2,3,4):
                assert sum(w*v**i for i,w in enumerate(law)) <= (1+(v-1)*rho)**k
                n+=1
    return n

def mixed():
    tests=faces=repeated=0
    for H,R,n in product((4,5,6),(1,2,3),(1,2)):
        T=2*n+2
        def step(x,i):
            row=list(x)
            row[i]=(row[i]+1)%(H,H,R,T)[i]
            return tuple(row)
        for layers in (range(R),(R-1,)):
            chosen=set()
            total=0
            for x in product(range(H),range(H),layers,range(n+1)):
                for i in (0,1,3):
                    if i==3 and x[3]==n:
                        continue
                    y=step(x,i)
                    z=step(x,2)
                    face=((x,2),(z,i),(y,2),(x,i))
                    assert face.count((x,2))==1
                    assert (face[1]==face[3])==(R==1)
                    repeated+=face[1]==face[3]
                    total+=1
                    if all(step(x,j) not in chosen and
                           tuple((a-(j==r))%(H,H,R,T)[r] for r,a in enumerate(x)) not in chosen
                           for j in (0,1,3)):
                        chosen.add(x)
            assert len(chosen)*21>=total
            assert total==(3*n+2)*len(layers)*H*H
            for x in chosen:
                for j in (0,1,3):
                    assert step(x,j) not in chosen
            faces+=total
            tests+=1
    return tests,faces,repeated

if __name__=="__main__":
    print("trace identities, dropped endpoint failures",*trace_weights())
    print("central covering charges",cover_charge())
    print("dependent indicator moment tests",averaging())
    print("slab lists, faces, repeated tangential connectors",*mixed())

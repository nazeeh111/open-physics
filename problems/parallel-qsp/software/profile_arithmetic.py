"""Arithmetic checks of the window inequalities in the paper, independent of Lean."""
from fractions import Fraction as Q
from math import prod, floor
from itertools import combinations,product
from random import Random


def require(ok,info):
    if not ok:raise ValueError(info)


def hit(a,b,x):
    candidates=[(2*(1-v),v) for v in (a,b) if v>0]
    u=min(candidates)[0]
    for i,j in product((0,1),repeat=2):
        init=x+i*a+j*b
        z=init+(floor((a+b-1-init)/u)+1)*u
        if a+b-1<z<1:
            return True
    return False


def grid():
    tested=exceptions=0
    for m in range(2,20):
        for k,l in product(range(m),repeat=2):
            if k+l==0:continue
            for j in range(-m,m+1):
                a,b,x=Q(k,m),Q(l,m),Q(j,m)
                tested+=1
                if hit(a,b,x):continue
                exceptions+=1
                require(a==b and a>=Q(2,3) and (a/(2*(1-a))).denominator==1,(a,b,x))
                require(((x-1)/(2*(1-a))).denominator==1,("offset",a,b,x))
    require(not hit(Q(2,3),Q(2,3),Q(1)), "closed boundary")
    return tested,exceptions


def price():
    rng=Random(2367)
    for n in range(1,20):
        for _ in range(30):
            A,B=(Q(rng.randrange(-1000,1000),1000) for _ in range(2))
            x=Q(rng.randrange(1001),1000)
            d=(1-A)**2-A*A
            m2=max(A*A,(1-A)**2)+B*B
            need=(m2-(x-A)**2-B**2)
            rhs=x*(1-x)+(1-x)*max(d,0)+x*max(-d,0)
            require(need==rhs,("loss",A,B,x))
            vals=sorted([Q(rng.randrange(-50,51),10) for _ in range(n)])
            if n%2==0:
                q=n//2
                sigma=sum(vals[:q])-sum(vals[q:])
                require(-sigma==sum(abs(k-vals[q]) for k in vals),"median")
            H,J,K=sorted([Q(rng.randrange(1,100),10) for _ in range(3)])
            for t,s,u in [(H,J,K),(K,H,J),(J,H,K)]:
                require(min(t/(s*u),s/(t*u))<=1/max(s,u),("choice",t,s,u))
    return 570


def small():
    # Reconstruct the exact optimality criterion for all 4 through 12 roots
    # at well-spaced small rational distances. Enumerate every assignment,
    # checking the lower probes, complementary parity and the winning row.
    count=0
    for n in range(4,13):
        for g in (0,1,2):
            r=[Q(20*n+5+g*i,20*n) for i in range(n-1)]
            q=n//2
            full=prod(r)
            B=sum(1+1/x for x in r)
            require(r[-1]<3 and full<=Q(27,10)*B,"full peak")
            require(prod(r[q:])<=Q(27,10)*sum(1+1/x for x in r[q:]),"second peak")
            best=prod(r[:q])
            for length in set([q,n-q]):
                for row in combinations(r,length):
                    require(prod(row)>=best,("sublist",n,row))
                    count+=1
    return count


if __name__=="__main__":
    print("prices",price(),"labelled divisions",small(),flush=True)
    print("progressions and expected misses",grid(),flush=True)

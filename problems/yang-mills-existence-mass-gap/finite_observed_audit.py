"""Independent checks for exact marker order and the spectral envelope."""
from collections import Counter
from fractions import Fraction as F
from itertools import product


def signword(k):
    # State weights after the final sign in each time difference.
    # First marker at t=2. The next marker starts two sign steps
    # after the last sign of its predecessor.
    def step(a,b,n):
        return (1+F(a*b,2**n))/2
    mass = {-1:F(1,2),1:F(1,2)}
    for i in range(k):
        out = {-1:F(0),1:F(0)}
        for u,x,y in product((-1,1), repeat=3):
            power = 2 if (i==k-1 and k%2) else 1
            out[y] += mass[u]*step(u,x,2)*step(x,y,2)*(y-x)**power
        mass=out
    assert sum(mass.values()) == F(-9,64)**(k//2)*F(3,2)**(k%2)
    return sum(mass.values())


def interlace(n):
    # Deterministic geometric weights. Solve the secular equations
    # on the radial sector independent of the odd test states.
    pi=[2**(-j) for j in range(1,n+1)]
    pi=[p/sum(pi) for p in pi]
    rates=[2**(-j) for j in range(1,n+1)]
    lam=[1-x/2 for x in rates]
    rsum=sum(x*y for x,y in zip(pi,rates))
    def sec(x):
        return sum(t*r*r/(x-l) for t,r,l in zip(pi,rates,lam))/(2*rsum)-1
    for i in range(1,n):
        a,b=lam[i-1],lam[i]
        for _ in range(52):
            x=(a+b)/2
            if x in (a,b):
                break
            if sec(x)>0:
                a=x
            else:
                b=x
        x=(a+b)/2
        raw=[r/(x-l) for r,l in zip(rates,lam)]
        norm=sum(p*t*t for p,t in zip(pi,raw))**.5
        f=[t/norm for t in raw]
        assert abs(sum(p*t for p,t in zip(pi,f))) < 2e-9
        assert sum(p*abs(t) for p,t in zip(pi,f))**2 <= 4*sum(pi[i:])+1e-9
        rmean=sum(p*r*t for p,r,t in zip(pi,rates,f))/rsum
        image=[v-r*(v-rmean)/2 for r,v in zip(rates,f)]
        assert max(abs(u-x*t) for t,u in zip(f,image)) < 1e-8
    return n-1


def quantiles():
    # Use a finite discretization of a distribution with repeated
    # quantiles to distinguish the grouping rule at atoms.
    N=8
    vals=sorted(F(48+i//17,64) for i in range(2**N))
    grouped=Counter()
    for i in range(1,N+1):
        index=(2**N)-(2**(N-i))-1
        grouped[vals[index]]+=F(1,2**i)
    grouped[vals[-1]]+=F(1,2**N)
    assert len(grouped)<N+1
    for x in grouped:
        assert sum(p for u,p in grouped.items() if u>=x)<=2*grouped[x]
    for l in range(81):
        moment=sum(x**l for x in vals)/len(vals)
        a=sum(p*x**l for x,p in grouped.items())
        assert a/2<=moment<=a


if __name__=="__main__":
    for k in range(2,31):
        assert signword(k)
    print("29 sign markers including odd orders passed")
    print(sum(interlace(n) for n in range(2,13)),
          "interlacing roots and tail norms passed")
    quantiles()
    print("81 rational quantile-grouped moment bounds passed")

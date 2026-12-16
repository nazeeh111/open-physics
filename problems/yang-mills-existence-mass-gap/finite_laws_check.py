"""Exact single-line and observed-array checks, including the M+1 extremal event."""
from fractions import Fraction as F
from itertools import product
from math import prod


def nodes(k):
    old=[F(j,8*(k+1)) for j in range(1,k+1)]
    star=F(1,2)
    weights=[prod((star-y)/(x-y) for y in old if y!=x) for x in old]
    eps=F(1,2*k)/(1+max(map(abs,weights)))
    law0={x:F(1,k) for x in old}
    law1={x:F(1,k)-eps*l for x,l in zip(old,weights)}
    law1[star]=eps
    assert min(law1.values())>0
    for n in range(k):
        for a in range(n+1):
            value=lambda nu:sum(w*x**a*(1-x)**(n-a) for x,w in nu.items())
            assert value(law0)==value(law1)
    diff=sum(w*x**k for x,w in law1.items())-sum(w*x**k for x,w in law0.items())
    assert diff==eps*prod(star-x for x in old)>0
    return law0,law1,diff


def expectation(k,pi,law,weight):
    rate={h:F(1,2**h[0]) for h in pi}
    average=sum(pi[h]*rate[h] for h in pi)
    Q={(h,g):(1-rate[h])*(h==g)+rate[h]*pi[g]*rate[g]/average
       for h,g in product(pi,repeat=2)}
    state={(h,x):pi[h]*w*weight(h) for h in pi for x,w in law[h].items()}
    for t in range(1,4*k-1):
        refresh={g:sum(w*Q[h,g] for (h,x),w in state.items()) for g in pi}
        state={(h,x):((w+refresh[h]*law[h][x])/2)*(x if t%4==2 else 1)
               for (h,x),w in state.items()}
    return sum(state.values())


def signs(k):
    # Two time lines have opposite assigned differences, and there
    # are 2k independent spatial lines. Each spatial event costs 3/16.
    total=F(0)
    for pattern in product((-1,1),repeat=k):
        line=F(1,2)*F(3,8)**k
        for a,b in zip(pattern,pattern[1:]):
            line*=F(3 if a==b else 5,8)
        total+=line*line*F(3,16)**(2*k)
    assert total==2*F(3,16)**(2*k+2)*(F(9,64)*F(34,64))**(k-1)>0
    for bits in product((0,1),repeat=4):
        for differences in product((-2,0,2),repeat=4):
            terms=[b*d*c for b,d,c in zip(bits,differences,(1,-1,1,-1))]
            assert (abs(sum(terms))==8)==(all(bits) and len(set(terms))==1 and terms[0]!=0)
    return total


def test(k):
    nu0,nu1,delta=nodes(k)
    pi={(j,s):F(j,6) for j in (1,2) for s in (-1,1)}
    law={h:nu1 if h[1]==1 else nu0 for h in pi}
    const=lambda h:1
    p0=expectation(k,{(1,1):1},{(1,1):nu0},const)
    p1=expectation(k,pi,law,const)
    keep=F(1,2)**(4*(k-1))
    assert p1-p0==keep*delta/2
    for j in (1,2):
        observed=expectation(k,pi,law,lambda h:h[1]*(h[0]==j))
        assert observed==pi[j,1]*(1-F(1,2**(j+1)))**2*keep*delta
    prob=signs(k)
    mu=sum(x*w for x,w in nu0.items())
    assert prob*mu**(2*k)*(p1*p1-p0*p0)>0


if __name__=="__main__":
    for k in range(2,8):
        test(k)
    print("Exact agreement below k and nonzero first excess for k=2 through 7")
    print("12 exact sign-label overlaps and all 1296 one-site extremal assignments passed")
    print("Extremal M+1 event separates the two laws at both parities")

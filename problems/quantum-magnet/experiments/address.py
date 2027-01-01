"""The random-address calculation uses standard-library integer and rational checks.

To reproduce: python3 -B experiments/address.py
Only --record changes the archive. Each time is in units of one local reset.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import math
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]


def check(ok, reason):
    if not ok:
        raise AssertionError(reason)


def choose(n,k):
    return math.comb(n,k) if 0<=k<=n else 0


def central(j):
    return F(choose(2*j,j), 4**j)


@lru_cache(None)
def uniform(k):
    """Exact score in the spin sectors. The input uses k equally likely sites."""
    total=0
    weighted=F()
    for t in range(k%2,k+1,2):
        h=(k-t)//2
        mult=choose(k,h)-choose(k,h-1)
        total+=(t+1)*mult
        if t:
            weighted+=(t+1)*mult*(t+2)
    check(total==2**k,"multiplicity")
    return F(weighted,3*k*2**k)


def even_formula(k):
    if k==1:
        return F(1)
    check(k%2==0,"even k")
    return (1+(2*k+1-F(4,k+2))*central(k//2))/(3*k)


def test_weights():
    """All pairs of sign configurations up to nine controls, collected by distance."""
    counts=0
    error=F()
    for m in [1,3,5,7,9]:
        l=m//2
        majority=[x.bit_count()>l for x in range(1<<m)]
        bins=[0]*(m+1)
        for x,y in product(range(1<<m),repeat=2):
            bins[(x^y).bit_count()]+=int(majority[x]==majority[y])
            counts+=1
        a=[central(j) for j in range(l+1)]
        weights=[m*a[l]*a[j]*a[l-j]/(2*j+1) for j in range(l+1)]
        check(sum(weights)==1,"Parseval")
        for q in [F(),F(1,7),F(1,2),F(9,10),F(1)]:
            p=sum(n*((1-q)/2)**d*((1+q)/2)**(m-d) for d,n in enumerate(bins))/(1<<m)
            formula=(1+sum(w*q**(2*j+1) for j,w in enumerate(weights)))/2
            error=max(error,abs(p-formula))
    check(error==0,"Fourier calculation")
    for k in [1]+list(range(2,100,2))+[128,256,512,1024]:
        check(uniform(k)==even_formula(k),"even-spin expression")
    return dict(enumerated_pairs=counts,absolute_error=str(error),
                uniform={str(k):str(uniform(k)) for k in (1,2,3,4,6,8,16)})


def exp_bounds(x,n=36):
    """Bracket e^x for x >= 0 by a rational Taylor sum and geometric remainder."""
    assert 0<=x<n+2
    term=total=F(1)
    for j in range(1,n+1):
        term*=x/j
        total+=term
    return total,total+term*x/(n+1)/(1-x/(n+2))


def atan_bounds(inv,n=24):
    """Alternating series at 1/inv. n must be even."""
    assert inv>1 and n%2==0
    t=F(1,inv)
    a=sum((-1)**j*t**(2*j+1)/(2*j+1) for j in range(n))
    return a,a+t**(2*n+1)/(2*n+1)


def bracket():
    """Exact sign proofs, including the bound C_k <= 1 for the Poisson remainder."""
    a0=F(143100,10**6)
    a1=F(147005,10**6)
    target=F(13,15)
    lower=1/exp_bounds(a0)[1]
    partial=sum(even_formula(2**j)*(2*a1)**j/math.factorial(j) for j in range(11))
    # Positive terms through 10, all remaining coefficients replaced by 1.
    tail=(2*a1)**11/math.factorial(11)/(1-(2*a1)/12)
    upper=(partial+tail)/exp_bounds(2*a1)[0]
    check(upper<target<lower,"sign bracket")
    x,y=atan_bounds(5),atan_bounds(239)
    p0=16*x[0]-4*y[1]
    p1=16*x[1]-4*y[0]
    lo,hi=(a0*p0)**2/2,(a1*p1)**2/2
    check(F(10105,100000)<lo<hi<F(10665,100000),"scaled lifetime interval")
    return dict(a_lower=str(a0),a_upper=str(a1),lower_gap=float(lower-target),
                upper_gap=float(target-upper),scaled_time_lower=float(lo),
                scaled_time_upper=float(hi),poisson_tail_before_weight=float(tail))


@lru_cache(None)
def weights(m):
    """Positive recurrence, renormalized to avoid subtracting nearly equal scores."""
    l=m//2
    a=[1.]
    for j in range(l):
        a.append(a[-1]*(2*j+1)**2*(2*l-2*j)/((2*j+3)*(2*j+2)*(2*l-2*j-1)))
    assert len(a)==l+1 and all(t>0 for t in a)
    return a,math.fsum(a)


@lru_cache(None)
def port(j):
    """For j>12 use C_4096, an upper bound by splitting."""
    return float(even_formula(2**min(j,12)))


def scores(b,time):
    m=2*((2**b+b-1)//b//2)+1
    w,norm=weights(m)
    def flip(t):
        return -math.fsum(v*math.expm1(-(2*j+1)*t) for j,v in enumerate(w))/(2*norm)
    e=flip(time)
    q=math.exp(-time)
    low=q*(1-e)**b
    high1=q*(1-flip(2*time))**(b/2)
    high2=q*math.fsum(port(j)*math.comb(b,j)*(2*e)**j*(1-2*e)**(b-j)
                      for j in range(b+1))
    return tuple((1+3*x)/4 for x in (low,high1,high2))


def crossing(b,which):
    lo,hi=0.,1.
    for _ in range(54):
        mid=(lo+hi)/2
        if scores(b,mid)[which]>.9:
            lo=mid
        else:
            hi=mid
    return (lo+hi)/2


def finite_data():
    # We keep the uniform-address bound monotone. We truncate
    # its tail with C_{4096}, since splitting cannot increase the optimum.
    out=[]
    for b in [2,4,6,8,10,12,14,16,18]:
        low,one,two=[crossing(b,k) for k in range(3)]
        upper=min(one,two)
        m=2*((2**b+b-1)//b//2)+1
        x=scores(b,.1/b**2)
        check(low<=upper and x[0]<=min(x[1:])+1e-12,"bracket")
        out.append(dict(b=b,n=2**b,m=m,spins=2**b+b*m,lower90=low,
                        upper90=upper,scaled_low=low*b*b,scaled_high=upper*b*b,
                        example=list(x)))
    return out


def match(x,y):
    if type(x)!=type(y):return False
    if isinstance(x,dict):return x.keys()==y.keys() and all(match(x[k],y[k]) for k in x)
    if isinstance(x,list):return len(x)==len(y) and all(match(a,b) for a,b in zip(x,y))
    if isinstance(x,float):return math.isclose(x,y,abs_tol=1e-13,rel_tol=2e-10)
    return x==y


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record',action='store_true')
    arg=parser.parse_args()
    data=dict(source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              exact=test_weights(),limit90=bracket(),finite=finite_data())
    path=ROOT/'runs'/'address.json'
    if arg.record:
        tmp=ROOT/'work'/'address.new'
        tmp.parent.mkdir(exist_ok=True)
        tmp.write_text(json.dumps(data,indent=2,allow_nan=False)+'\n')
        tmp.replace(path)
    else:
        check(match(data,json.loads(path.read_text())),"reference mismatch")
    print(data['exact'],data['limit90'])
    for row in data['finite']:
        print(row['b'],row['m'],row['spins'],row['scaled_low'],row['scaled_high'])

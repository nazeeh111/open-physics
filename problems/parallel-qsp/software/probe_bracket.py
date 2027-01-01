"""Certified relative bracket at two probes with arbitrary positive ratios.

A bracket here is for min_S max(R_S,R_complement). It is not a claim
about any continuous maximum. The inputs list occurrences explicitly.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import prod
from pathlib import Path
import json

from probe_check import need, rat, read, threshold


def logfloor(x, base):
    if x < 1:
        j = logfloor(1/x,base)
        return -j if base**j*x==1 else -j-1
    a,b = 0,1
    while base**b <= x:
        a,b = b,2*b
    while a+1 < b:
        c = (a+b)//2
        if base**c > x:
            b = c
        else:
            a = c
    return a


def bracket(ratios, delta=Q(1,10), limit=200000):
    need(type(ratios) is list,"expected a list of ratios")
    r = [x if type(x) is Q else rat(x) for x in ratios]
    n = len(r)
    q = n//2
    need(n>=2 and n%2==0 and min(r)>0,"even list of positive ratios")
    need(type(delta) in (Q,int) and 0<delta<=1,"tolerance")
    s = 1+Q(delta)/n
    j = [logfloor(x,s) for x in r]
    J = max(j)-min(j)
    start = q*J+1-min(j)
    w = [v+start for v in j]
    target = threshold([1]*n,w)
    # Here d exceeds the whole score. No carry can occur. Eliminate the
    # large size penalties analytically and store only reachable scores.
    states = {0:(1,0)}
    peak = 1
    den = 1
    for i,(x,price) in enumerate(zip(r,w)):
        den *= x.denominator
        dst = {k:(a*x.denominator,mask) for k,(a,mask) in states.items()}
        for k,(a,mask) in states.items():
            z = k+price
            offer = a*x.numerator
            if z not in dst or offer<dst[z][0]:
                dst[z] = (offer,mask | (1<<i))
                need(len(dst)<=limit,"state budget")
        states = dst
        peak = max(peak,len(states))
    u,mask = min(v for k,v in states.items() if target<=k<=q*(q*J+1+J))
    row = [i for i in range(n) if (mask>>i)&1]
    lo = Q(u,den)
    hi = max(lo,prod(r)/lo)
    need(len(row)==q and prod(r[i] for i in row)==lo and hi<=(1+delta)*lo,"bracket")
    return {"lower":lo,"upper":hi,"indices":row,"width":peak,"scores":w}


def replay(ratios, delta, result, limit=200000):
    """Independent check with count and score, using the supplied integers."""
    need(type(ratios) is list,"expected a list of ratios")
    r = [x if type(x) is Q else rat(x) for x in ratios]
    n = len(r)
    q = n//2
    need(n>=2 and n%2==0 and min(r)>0 and type(delta) in (Q,int) and 0<delta<=1,"inputs")
    need(type(result) is dict and {"scores","indices","lower","upper"}<=set(result),
         "malformed bracket")
    w,take = result["scores"],result["indices"]
    need(type(w) is list and type(take) is list,"expected lists of scores and indices")
    need(len(w)==n and all(type(j) is int for j in w),"scores")
    need(all(type(i) is int and 0<=i<n for i in take) and len(take)==len(set(take))==q,
         "indices")
    total = sum(w)
    states = {(0,0):Q(1)}
    for i in range(n-1,-1,-1):
        dst = {}
        for (k,s),cost in states.items():
            for use in (1,0):
                if not q-i<=k+use<=q:
                    continue
                key = (k+use,s+w[i]*use)
                val = cost*r[i] if use else cost
                if key not in dst or val<dst[key]:
                    dst[key]=val
                    need(len(dst)<=limit,"verification budget")
        states = dst
    lower = min(val for (k,t),val in states.items() if k==q and 2*t>=total)
    a = prod(r[i] for i in take)
    upper = max(a,prod(r)/a)
    lo,hi = (x if type(x) is Q else rat(x) for x in (result["lower"],result["upper"]))
    need(lower==lo and upper==hi and
         0<lower<=upper<=(1+delta)*lower,"uncertified bracket")
    return lower,upper


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("ratios",type=Path,help="JSON list of positive integers or rational strings")
    parser.add_argument("--delta",type=Q,default=Q(1,10))
    parser.add_argument("--limit",type=int,default=200000)
    opt = parser.parse_args()
    lst = read(opt.ratios)
    res = bracket(lst,opt.delta,opt.limit)
    replay(lst,opt.delta,res,opt.limit)
    serialized = json.dumps(res,default=str,sort_keys=True)
    replay(lst,opt.delta,json.loads(serialized),opt.limit)
    print(serialized)

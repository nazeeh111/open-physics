"""Recheck the midpoint collections with a simpler analytic sufficient test.

This program does not use profile_samples. Only standard Python is needed.
"""
from pathlib import Path
from math import prod
from fractions import Fraction as Q
from argparse import ArgumentParser
import json
import csv


def require(ok,where):
    if not ok:
        raise ValueError(where)


def unique(pairs):
    obj=dict(pairs)
    require(len(obj)==len(pairs),"duplicate keys")
    return obj


def grouped_product(seq):
    layer=[prod(seq[i:i+64]) for i in range(0,len(seq),64)]
    while len(layer)>1:
        layer=[prod(layer[j:j+2]) for j in range(0,len(layer),2)]
    return layer[0]


def case(folder, row):
    require(all(row[k].isdigit() for k in ("p","parity","spread","n","support")),"natural numbers")
    power=int(row["p"])
    bit=int(row["parity"])
    spread=int(row["spread"])
    require(power in (8,10,12,14,16) and bit in (0,1) and spread in (0,2,4),"set")
    file=folder/f"window-{power}-{bit}-{spread}.json"
    doc=json.loads(file.read_bytes(),object_pairs_hook=unique)
    require(type(doc) is dict and all(type(n) is int for n in doc.values()),"integer data")
    # Compute the same truncated sum in reverse order.
    u=Q(0)
    for i in range(power,-1,-1):
        u=u/9+Q(2,3*(2*i+1))
    n=(1<<power)+bit
    m=n-1
    q=n//2
    x=m*(1+(power+1)*u)
    c=x.numerator//x.denominator
    d=m*m
    first=d+c-(m-1)*spread
    require(doc==dict(power=power,parity=bit,spread=spread,amplitude_degree=n,
                      first_numerator=first,denominator=d,step=2*spread,left_count=q),"input")
    require(int(row["n"])==n and int(row["support"])==(n if spread else 2),"size")
    sites=[first+2*spread*j for j in range(m)]
    z=sites[-1]
    require(d<sites[0]<=z<3*d,"site geometry")
    # Use the worst site for every term in the derivative sum.
    # e > 2.71828 follows already from twelve terms of the power series.
    a,b=grouped_product(sites[:q]),grouped_product(sites[q:])
    for count,num in ((m,a*b),(m-q,b)):
        require(100000*num*z<=271828*count*(z+d)*d**count,"maximum at right")
    lo,hi=(str(row[k]) for k in ("normalized_lo","normalized_hi"))
    def ticks(s):
        i,j=s.split(".")
        require(i.isdigit() and j.isdigit() and len(j)==10,"decimal")
        return int(i+j)
    lower,upper=ticks(lo),ticks(hi)
    require(0<=lower<=upper<=lower+1,"bracket width")
    x=a*10**10
    y=n*d**(2*q)
    require(lower**2*y <= x**2 <= upper**2*y,"normalized squared cost")
    return (power,bit,spread)


def suite(folder):
    with (folder/"limits.csv").open(encoding="ascii",newline="") as f:
        reader=csv.DictReader(f)
        require(reader.fieldnames==["p","parity","spread","n","support","normalized_lo","normalized_hi"],"columns")
        rows=list(reader)
        require(all(None not in row and None not in row.values() for row in rows),"row width")
    expected={(p,t,g) for p in (8,10,12,14,16) for t in (0,1) for g in (0,2,4)}
    require(len(rows)==len(expected),"rows")
    known=set()
    for row in rows:
        key=case(folder,row)
        known.add(key)
        print("verified",*key,flush=True)
    require(known==expected,"missing row")
    print("all 30 profiles verified")


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("folder",type=Path)
    suite(p.parse_args().folder)

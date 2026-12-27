#!/usr/bin/env python3
"""Check the band formula against the count proofs with a separate rational series."""
from argparse import ArgumentParser
from csv import DictWriter
from fractions import Fraction as Q
from io import StringIO
from math import ceil
from pathlib import Path

from countcuts_check import verify
from verify import read, require


def log_interval(x, n=48):
    """Natural log. Every call here has 1/2 <= x <= 2."""
    require(Q(1,2)<=x<=2,"log series range")
    z = (x-1)/(x+1)
    total = 2*sum(z**(2*i+1)/(2*i+1) for i in range(n))
    tail = 2*abs(z)**(2*n+1)/((2*n+1)*(1-z*z))
    return total-tail,total+tail


def log_cost(a):
    # Subtract the common optimum tangent of both terms V(b,v)
    # before taking logs. This keeps the ratios near one.
    result = [Q(0),Q(0)]
    for d,v in ((3*a+1,a+1),(3*a+2,a)):
        for m,t in ((v,Q(3*v,d)),(d-v,Q(3*(d-v),2*d))):
            low,high = log_interval(t)
            result[0] += m*low
            result[1] += m*high
    return result


def exp_at(y):
    require(0<=y<1,"log squared cost range")
    total = term = Q(1)
    for i in range(1,33):
        term *= y/i
        total += term
    return total,total+2*term*y/33


def show(x,up=False):
    scale = 10**20
    a = ceil(x*scale) if up else int(x*scale)
    return f"{a//scale}.{a%scale:020d}"


def batch(folder,write=False):
    rows = []
    low_two, high_two = log_interval(Q(2),80)
    for m in (3,21,1001,10**6+1,10**9+1,10**18+1):
        a = (m-1)//2
        types = [[-1,0,m],[1,0,m],[0,0,m]]
        doc = read(folder/f"band-{m}.json")
        ans = verify(doc,types,72,True,True)
        require(doc["best"]==[a,a,a+1],"wrong assignment")
        left,right = ans["log2_squared"]
        base = 1 << ans["precision"]
        lo,hi = log_cost(a)
        require(left*high_two<=lo*base<=hi*base<=right*low_two,"formula disagrees")
        # Round the log bracket outward to limit the size of later rationals.
        grid = 10**36
        lower = exp_at(Q(int(lo*grid),grid))[0]
        upper = exp_at(Q(ceil(hi*grid),grid))[1]
        require(ceil(73780*lower**2)==ceil(73780*upper**2),"ambiguous direct charge")
        # For all m>=3 use (25/729)^m <= (25/729)^3, avoiding huge powers.
        words = Q(9,8)-Q(25,729)**3/8-Q(702,100000)
        require(m<21 or upper<Q(11,10)<words, "amplitude comparison")
        rows.append(dict(m=m,degree=6*m,direct_depth=3*a+2,
                         K2_minus_1_lo=show(lower-1),K2_minus_1_hi=show(upper-1,True),
                         direct_trials=ceil(73780*upper**2),
                         word_trials_floor=ceil(73780*words**2)))
    buf = StringIO()
    out = DictWriter(buf,list(rows[0]),lineterminator="\n")
    out.writeheader()
    out.writerows(rows)
    dest = folder/"bands.csv"
    if write:
        dest.write_bytes(buf.getvalue().encode())
    require(dest.read_bytes()==buf.getvalue().encode(),"table mismatch")
    print(buf.getvalue(),end="")


if __name__=="__main__":
    a = ArgumentParser(description=__doc__)
    a.add_argument("folder",type=Path,nargs="?",default=Path(__file__).resolve().parents[1]/"countcuts")
    a.add_argument("--write",action="store_true")
    args = a.parse_args()
    batch(args.folder,args.write)

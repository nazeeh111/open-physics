"""Check explicit challenging spectra by direct evaluation of all 256 sites.

This second calculation uses the unreduced polynomial, a positive exponential
series and exact fractions. It does not import the interval checker.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from functools import lru_cache
from math import prod
from pathlib import Path
import json


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def grid(s):
    a = 640*F(s)
    need(a.denominator==1,"off the input lattice")
    return int(a)


def run(root):
    rows = json.loads((root/"purity.json").read_text())["sites"]
    sites = [(grid(a),grid(b)) for a,b,m in rows if m==1]
    need(len(rows)==len(sites)==256,"wrong number of sites")
    center = prod((160-a)**2+b*b for a,b in sites)
    need(center>0,"normalizing value")

    @lru_cache(maxsize=None)
    def difference(x):
        need(-1<=x<=1,"domain")
        p,q = 640*x.numerator,x.denominator
        response = F(prod((p-a*q)**2+(b*q)**2 for a,b in sites),center*q**512)
        t = F(86371,10000)*(x-F(1,4))**2
        need(0<=t<14,"argument")
        # After term 85, successive ratios are < 14/86. The whole
        # remaining positive tail is smaller than the final term if t>0.
        s = w = F(1)
        for n in range(1,86):
            w = w*t/n
            s += w
        return 1/(s+w)-response,1/s-response

    def spectrum(xs):
        need(all(x>=0 for x in xs) and sum(xs)==1,"density spectrum")
        return tuple(sum(x**2*difference(x)[side] for x in xs) for side in (0,1))

    def confirm(name, interval, lo, hi):
        need(F(lo)<=interval[0]<=interval[1]<=F(hi),name)
        print(name,"in",lo,hi)

    def equal_tail(a,m):
        x=F(a)
        return spectrum([x]+[(1-x)/m]*m)

    confirm("single response",difference(F("0.731466112759732")),
            "0.00083548004431622","0.00083548004431623")
    confirm("rank four",equal_tail("0.80774376371855",3),
            "0.00049639327394555","0.00049639327394556")
    confirm("rank five",equal_tail("0.807595123000408",4),
            "0.00049638204602786","0.00049638204602788")
    confirm("exclusion threshold",equal_tail("0.807744",3),
            "0.000496393","0.000496394")
    confirm("equal spectrum",spectrum([F(1,4)]*4),"0","0")
    confirm("opposite sign",spectrum([F("0.2622"),F("0.2378")]*2),
            "-0.0000000007","-0.0000000006")
    v=F("0.01222169100167316")
    x=F(1,4)
    confirm("negative extremal witness",spectrum([x-v,x+v]*2),
            "-0.0000000006405048393297","-0.0000000006405048393296")
    print("All seven direct checks passed.")


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("--root",type=Path,default=Path(__file__).resolve().parent.parent/"polish")
    run(ap.parse_args().root)

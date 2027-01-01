"""Generate the lifted-height diagram from rational samples of the level.

The curve is illustrative. The continuous bounds are independently checked
by robust.py. Use --write to regenerate heightdata.tex in a checkout.
"""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import argparse
import json

from robust import ALL, BEST, X0, P_LO, P_HI, complement, read, value, unique

HERE = Path(__file__).resolve().parent
CAP = F(1,4)


def check(ok):
    if not ok:
        raise ArithmeticError("invalid height sample")


def inverse(roots, x, level, up):
    # v is measured in units of 2^-36. Zero may slightly exceed P_LO.
    scale = 2**36
    if value(roots,ALL,x) >= level:
        return F(0)
    if value(roots,ALL,x,CAP) <= level:
        return CAP
    lo, hi = 0, scale//4
    while lo+1 < hi:
        mid = (lo+hi)//2
        if value(roots,ALL,x,F(mid,scale)) <= level:
            lo = mid
        else:
            hi = mid
    return F(hi if up else lo,scale)


def dec(q):
    n = round(q*10**5)
    return f"{n//100000}.{n%100000:05d}"


def radical(q):
    return F(isqrt(q.numerator*10**28//q.denominator),10**14)


def diagram():
    roots=read(json.loads((HERE/'band.json').read_text(),object_pairs_hook=unique))
    report=json.loads((HERE/'robust.json').read_text())
    check(value(roots,ALL,X0)>P_LO)
    sites=report["factors"]
    blocks=[BEST,complement(BEST)]
    contacts=[tuple(map(F,sites[''.join(map(str,b))]["x_and_v_bounds"])) for b in blocks]
    xs=sorted(set([F(i,96) for i in range(-96,97)]+[X0]+[c[0] for c in contacts]))
    samples=[]
    for x in xs:
        lo=inverse(roots,x,P_LO,False)
        hi=inverse(roots,x,P_HI,True)
        check(0<=lo<=hi<=CAP and hi-lo<=F(1,2**32))
        samples.append((x,lo,hi))
    maxima=[radical(value(roots,b,c[0],c[2])) for b,c in zip(blocks,contacts)]
    points=[[],[],[]]
    for x,lo,hi in samples:
        q=(x+1)*6
        points[0].append((q,12*lo))
        for j,b in enumerate(blocks):
            y=radical(value(roots,b,x,lo))/maxima[j]
            yh=radical(value(roots,b,x,hi))/maxima[j]
            check(0<=y<=yh<=1+F(1,10**8) and yh-y<F(1,10**7))
            points[j+1].append((q,3*y))
    lines=[]
    for name,series in zip(["heightPath","firstPath","secondPath"],points):
        lines.append(r"\def"+"\\"+name+"{%")
        for i in range(0,len(series),5):
            lines.append(" ".join(f"({dec(x)},{dec(y)})" for x,y in series[i:i+5])+"%")
        lines.append("}")
    return "\n".join(lines)+"\n",len(xs)


if __name__ == '__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    result,n=diagram()
    if ap.parse_args().write:
        (HERE.parent/'heightdata.tex').write_text(result,encoding='utf-8')
    path=next((p/'heightdata.tex' for p in [HERE.parent,HERE.parent.parent]
               if (p/'heightdata.tex').is_file()),None)
    check(path and path.read_text(encoding='utf-8')==result)
    print("Checked diagram samples",n,"per curve")

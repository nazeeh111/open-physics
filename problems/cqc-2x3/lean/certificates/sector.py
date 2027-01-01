"""Exact grid and measurement checks for the accompanying note.

Run with python3 -IB anc/sector.py. The CSV endpoints are integers
in units of 10^(-8). Counting rows or areas establishes no Lean decision.
"""
from pathlib import Path
from fractions import Fraction
import csv
from collections import Counter

S = 100000000


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read():
    boxes={}
    with Path(__file__).with_name("sector.csv").open(newline="") as inp:
        for r in csv.DictReader(inp):
            i=int(r["address"])
            q=tuple(int(r[f]) for f in ("left","right","bottom","top"))
            a,b,c,d=q
            require(i not in boxes and 0<=i<1753,"address")
            require(0<=a<b<=S and 0<c<d<=S and b*b+d*d<S*S,"box")
            boxes[i]=q
    require(len(boxes)==327,"version")
    require(Counter("B" if i<992 else "T" if i<1272 else "U" for i in boxes)
            ==Counter(B=3,T=3,U=321),"families")
    return boxes


def sweep(boxes):
    # The vertical union is constant between successive endpoints.
    edges=sorted({v for q in boxes.values() for v in q[:2]})
    area=0
    for l,r in zip(edges,edges[1:]):
        intervals=sorted((b,t) for x,y,b,t in boxes.values() if x<=l<r<=y)
        end=0
        for b,t in intervals:
            area+=(r-l)*max(0,t-max(end,b))
            end=max(t,end)
    return Fraction(area,S*S)


def grid(vals):
    vals=sorted(set(vals))
    return sorted([2*x for x in vals]+[l+r for l,r in zip(vals,vals[1:])])


def check(boxes):
    first={i:boxes[i] for i in range(1272,1352)}
    xs=grid(x for q in first.values() for x in q[:2])
    zs=grid(z for q in first.values() for z in q[2:])
    require((min(xs),max(xs))==(0,32000000) and
            (min(zs),max(zs))==(50000000,100000000),"bounding rectangle")
    for x in xs:
        for z in zs:
            require(any(2*a<=x<=2*b and 2*c<=z<=2*d for a,b,c,d in first.values()),
                    ("hole",x,z))
    area=sum((b-a)*(d-c) for a,b,c,d in first.values())
    require(len(xs)*len(zs)==765,"strata")
    require(sweep(first)==Fraction(area,S*S)==Fraction(1,25),"area")
    require([i for i,(l,r,b,t) in first.items()
             if l*75<=7*S<=r*75 and b*25<=8*S<=t*25]==[1311],"worked example")
    print("All 765 open faces, edges and vertices covered. Area 1/25.")
    from itertools import combinations
    for (l,r,b,t),(u,v,w,z) in combinations(boxes.values(),2):
        require(r<=u or v<=l or t<=w or z<=b,"interiors overlap")
    def sq(x):
        return max(x,0)**2
    cut = sum(sq(r-b)-sq(l-b)-sq(r-t)+sq(l-t) for l,r,b,t in boxes.values())
    require(cut==4123797297081,"diagonal loss")
    require([i for i,(l,r,b,t) in boxes.items() if r>b]==[1746,1747,1750,1751],"crossing")
    area = sweep(boxes)-Fraction(cut,2*S*S)
    # Independent integration of the clipped heights with the trapezoidal rule.
    # Breakpoints l, r, b and t make each height exactly piecewise affine.
    total=0
    for l,r,b,t in boxes.values():
        def height(x):
            return max(0,t-max(b,x))
        points=sorted({l,r}|{y for y in [b,t] if l<y<r})
        total+=sum((v-u)*(height(u)+height(v)) for u,v in zip(points,points[1:]))
    require(total==1965348659985753 and area==Fraction(total,2*S*S),"net area")
    require(112*total>22*S*S,"fraction of the sector")
    require(min(b for l,r,b,t in boxes.values()) == S//5,"small triangle")
    require(area+Fraction(1,50)==Fraction(11826743299928765,10**17),"combined area")
    require(all(r<=22641509 or b>=S//4 for l,r,b,t in boxes.values()),"lower right")
    eta=Fraction(22641509,S)
    require(Fraction(1,2)+eta*eta==Fraction(5512637929797081,10**16),"purity")
    require(2*eta**2<Fraction(4,25),"upper bias")
    regions=[(0,21500000,20000000,25000000),
             (21500000,22641509,21250000,25000000),
             (0,16000000,25000000,50000000),
             (16000000,22641509,25000000,40000000),
             (16000000,19500000,40000000,60000000),
             (0,16000000,50000000,62000000)]
    for l,r,b,t in regions:
        inside = [(max(l,x),min(r,y),max(u,b),min(v,t)) for x,y,u,v in boxes.values()
                  if max(l,x)<min(r,y) and max(u,b)<min(v,t)]
        # A finite union of closed boxes is closed. Any hole in the rectangle
        # would therefore leave a relative open set of positive area.
        require(sweep(dict(enumerate(inside)))==Fraction((r-l)*(t-b),S*S),"six bands")
    print("All six covering rectangles and the purity threshold agree.")
    print("All 53,301 pairs of interiors are disjoint.")
    print("Exact area in the ordered disk =",area)
    print("The area exceeds 11/112 and hence one quarter of the sector.")


if __name__=="__main__":
    check(read())

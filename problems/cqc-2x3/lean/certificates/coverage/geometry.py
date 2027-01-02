"""Verify coverage.csv with Python 3.11+, using only integer geometry.

Coordinates in the CSV are in units of 1/100000000. Column old marks
the previous 734 addresses. Column new marks the cumulative theorem.
This code checks the planar geometry. It makes no quantum claim from
a source hash or from counting rows.
"""
from pathlib import Path
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import csv

N=100000000
D=8512016523546276
EXPECTED=[(734, 2000312500000000, 215, 242, 3237761402534303), (1049, 3442000000000000, 475, 697, 3869792043843394)]
DIGEST="a48e97732cb20f036fbcb334d95e0a6f97848ca40086f6b528c15eb0be726f60"


def require(p,reason):
    if not p:
        raise ValueError(reason)


def load():
    fn=Path(__file__).with_name("coverage.csv")
    require(sha256(fn.read_bytes()).hexdigest()==DIGEST,"wrong archive")
    raw=list(csv.reader(fn.read_text().splitlines()))
    require(raw.pop(0)==["index","label","left","right","bottom","top","old","new"],"columns")
    require(len(raw)==1753,"row count")
    rows,old,new={},{},{}
    for j,line in enumerate(raw):
        i,tag,l,r,b,t,y,z=line
        rect=l,r,b,t=tuple(map(int,(l,r,b,t)))
        require(str(j)==i and tag[1]==("B" if j<992 else "T" if j<1272 else "U"),j)
        require(0<=l<r and N//5<=b<t and max(l,b)<t and r*r+t*t<N*N,j)
        require(y in ("0","1") and z in ("0","1") and int(y)<=int(z),j)
        rows[j]=rect
        if y=="1":
            old[j]=rect
        if z=="1":
            new[j]=rect
    require(len(set(rows.values()))==len(rows) and len(old)==734,"distinct or size")
    return rows,old,new


def distance(rect):
    l,r,b,t=rect
    return l*l+max(b,l)**2


def holds(q,x,z,closed=False):
    a,b,c,d=q
    return a<=x and c<=z and ((x<=b and z<=d) if closed else (x<b and z<d))


def joined(items):
    end=None
    for a,b in sorted(items):
        if end is None:
            lo,end=a,b
        elif a>end:
            yield lo,end
            lo,end=a,b
        else:
            end=max(end,b)
    if end is not None:
        yield lo,end


def clip(q):
    a,b,c,d=q
    def pos(x):
        return max(0,x)**2
    return pos(d-a)-pos(d-b)-pos(c-a)+pos(c-b)


def by_x(rects):
    points=sorted({x for q in rects for x in q[:2]})
    total=0
    for a,b in zip(points,points[1:]):
        for c,d in joined((z,t) for l,r,z,t in rects if l<=a<b<=r):
            total+=clip((a,b,c,d))
    return total


def by_z(rects):
    levels=sorted({z for q in rects for z in q[2:]})
    total=0
    for c,d in zip(levels,levels[1:]):
        for a,b in joined((l,r) for l,r,z,t in rects if z<=c<d<=t):
            # Horizontal length at height z is clamp(z-a,0,b-a).
            lo=max(a,c)
            hi=min(b,d)
            if lo<hi:
                total+=(lo-a+hi-a)*(hi-lo)
            total+=2*(b-a)*max(0,d-max(b,c))
    return total


def check_disk(selection,k):
    # Every horizontal section of the selected rectangles starts
    # at zero and extends at least to the requested circular arc,
    # or reaches the diagonal. Endpoints are covered by closure.
    levels=sorted({N//5,N,*[z for q in selection.values() for z in q[2:]]})
    for z,t in zip(levels,levels[1:]):
        if z*z>=k:
            break
        intervals=joined((l,r) for l,r,b,u in selection.values() if b<=z<t<=u)
        a,b=next(intervals,(1,0))
        require(a==0 and (b>=t or b*b+z*z>=k),(z,t,a,b,k))


def verify(rows,s):
    d,i=min([(distance(v),i) for i,v in rows.items() if i not in s]+[(D,1753)])
    if i!=1753:
        a,b,c,t=rows[i]
        owners=[j for j,q in rows.items() if holds(q,a,max(a,c))]
        require(owners==[i],owners)
    check_disk(s,d)
    inner={i:q for i,q in rows.items() if distance(q)<d}
    require(inner.keys()<=s.keys(),"strict interior")
    check_disk(inner,d)
    q=[(0,N//5,0,N//5),*s.values()]
    area=by_x(q)
    require(area==by_z(q),"inconsistent integrals")
    return len(s),d,i,len(inner),area


def test():
    require(clip((0,2,0,2))==4 and clip((1,2,0,1))==0,"diagonal")
    for i in range(5):
        for j in range(i+1,6):
            for b in range(5):
                for t in range(b+1,6):
                    q=(i,j,b,t)
                    require(clip(q)==by_x([q])==by_z([q]),q)
    q=[(0,2,0,2),(0,2,0,2),(1,3,1,3)]
    require(by_x(q)==by_z(q)==7,"overlap")


if __name__=="__main__":
    test()
    rows,old,new=load()
    actual=[verify(rows,s) for s in (old,new)]
    require(actual==EXPECTED,actual)
    for n,d,i,m,a in actual:
        print(n,"both tests,",m,"strictly inside,",i,"limiting address")
        print("purity",Fraction(N*N+d,2*N*N),"area",Fraction(a,2*N*N))
    pair=(Fraction(N,4),Fraction(N,2))
    require([i for i,q in rows.items() if holds(q,*pair,closed=True)]==[444],"example")
    require(444 in new and 444 not in old,"extension")
    print("The rank-two example lies solely in rectangle 444.")

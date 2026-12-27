"""Scalar interval readback of both directions on selected U01 records.

The original arrays are interpolated without jets. All endpoints are
rational. No parser or rule choice from the Lean subdivision is used.
"""
from pathlib import Path
import argparse
import re
import sys
from functools import lru_cache
from math import comb
from itertools import product

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from disk_sample import F, Box, costs, require

C = F(79,100)
R = F(1,4)
N = 6


# Entry index and original endpoints in units of 10^-8.
BOUNDS = {
    1: (0,1000000,36875000,37500000),
    11: (0,4000000,37500000,40000000),
}

def inputs(source, project, index=1):
    coordinates = BOUNDS[index]
    block = ",".join(map(str,coordinates))
    lo,hi,base,top = [F(x,10**8) for x in coordinates]
    body = source.read_text().split(f"def rU01_{index:04d} : Entry :=")[1].split(f"def rU01_{index+1:04d}")[0]
    require("⟨⟨"+block+"⟩,.unrestricted," in body, "unexpected rectangle")
    bank, params = (int(x,16) for x in re.findall(r"0x[0-9a-f]+",body))
    require(bank.bit_length() <= 33*4*128 and params.bit_length() <= 47*4*64, "word lengths")

    def text(name):
        return (project/"CQC"/(name+".lean")).read_text()

    labels = re.findall(r"\| \.([TU]\d\d) => (\d+)",text("TileIndex").split("def indexFree")[1])
    pivots = text("FifthLabels").split("def endpoint")[1].split("def delta")[0]
    ends = {k:int(v) for k,v in re.findall(r"\| \.([TU]\d\d) => (\d+)",pivots)}
    require(len(labels) == len(ends) == 33 and sorted(int(i) for k,i in labels) == list(range(33)),
            "free labels")
    cat = text("RectCatalog")
    left,right = [F(0)]*4,[F(0)]*4
    for key,i in labels:
        block = cat.split("namespace "+key+"\n")[1].split("end "+key)[0]
        d = block.split("def dData : Entries := ![")[1].split("]]")[0]
        factor = F(int(d.split("![")[2].split("]")[0].split(",")[2]),10**13)
        pivot = F(ends[key],10**8)
        for j in range(4):
            v = bank // 2**(128*(4*int(i)+j)+84) % 2**42
            if not v:
                continue
            value = F(v,10**11)*factor
            if pivot <= base:
                left[j] += (1+pivot)*value
            else:
                require(pivot >= top, "crossed pivot")
                right[j] += (1-pivot)*value

    def entry(i):
        w = (params // 2**(64*i)) % 2**64
        return F((-1 if w%2 else 1)*(w//2),10**11)

    table = {i:tuple(entry(4*i+j) for j in range(4)) for i in (0,8,20,38,41,43,44,45,46)}

    def point(u,v):
        def interp(c):
            a,b,d,e = c
            return (1-u)*((1-v)*a+v*b) + u*((1-v)*d+v*e)
        x,z = lo+(hi-lo)*u, base+(top-base)*v
        return (x,z,*(interp(c) for c in table.values()),interp(left),interp(right))
    return point


@lru_cache(None)
def sums(s,t):
    return costs(s,t,N)


def exact(s,t):
    r = s.h+t.h
    require(r < 1, "series radius")
    err = r**N/(1-r)
    return tuple(Box(a,b+err) for a,b in zip(sums(s.l,t.l),sums(s.h,t.h),strict=True))


@lru_cache(None)
def divided(s,t,w):
    # First difference of W and second difference of s*K.
    d = f = F(0)
    for j in range(1,N):
        for k in range(1,j+1):
            a = F(comb(j+2,k+1),(j+2)*(2*j+3))*t**(j-k)
            for i in range(k):
                b = a*s**(k-i-1)*w**i
                d += (j-k+1)*b
                f += (k-i)*b
    return d, f


def coefficients(point, rect, rev):
    rows = [point(u,v) for u,v in product(*rect)]
    hull = [Box(min(r),max(r)) for r in zip(*rows,strict=True)]
    x,z,p,b,f,g,l,q,a1,b1,c1,left,right = hull
    if rev:
        return z,x,2-p,q,a1,b1,c1
    m = 1-z.square()
    atom = (1-z)*left+(1+z)*right
    d = z*(m*(f+F(2,3)*b)*C*F(1,2)-atom)
    return x,z,m*z.square()*p,d,m*l,m*C*g,Box(0)


def verify(point, rev, limit=22, scales=(F(1,60),F(1,60),1)):
    @lru_cache(None)
    def setup(rect):
        X,Z,h,q,A,B,E = coefficients(point,rect,rev)
        require(h.l > 0, "trial weight")
        s,t = X.square(),Z.square()
        k,d,w = exact(s,t)
        return X,h,q,A,B,E,s,t,k,d,w

    def test(rect, interval):
        X,h,q,A,B,E,s,t,k,d,w = setup(rect)
        y = Box(*interval)
        a = y-X
        p = A+B*a+E*a.square()
        head = h*X*w+q*a
        rhs = 2*y*head-h*s*k-2*h*X*d*a-a.square()*p
        u = y.square()
        # A tangent at zero keeps the unscaled determinant, even at y=0.
        if rhs.l > 0:
            low = F(7,100)+sum(u.l**i/(2*i+3) for i in range(1,18))
            if (h*low*rhs-head.square()).l > 0:
                return "zero"
        # Retain the displacement factor exactly at a contact.
        r = max(s.h,u.h)+t.h
        if r < R:
            d0,f0 = divided(s.l,t.l,u.l)
            d1,_ = divided(s.h,t.h,u.h)
            err = (N+1/(1-r))*r**(N-1)/(1-r)
            dw = Box(d0,d1+err)
            v = exact(u,t)[2]
            L = h*(d+(y+X).square()*f0)-p
            G = h*(v+X*(y+X)*dw)-q
            if L.l > 0 and (L*h*v-G.square()).l > 0:
                return "contact"
        return None

    stack = [(((F(0),F(1)),(F(0),F(1)),(F(-1),F(1))),0)]
    found = {"zero":0,"contact":0}
    while stack:
        box,depth = stack.pop()
        rule = test(box[:2],box[2])
        if rule:
            found[rule] += 1
            continue
        require(depth < limit, ("unresolved",rev,box))
        sizes = [(b-a)*scale for (a,b),scale in zip(box,scales,strict=True)]
        j = sizes.index(max(sizes))
        a,b = box[j]
        c = (a+b)/2
        stack.extend((box[:j]+(h,)+box[j+1:],depth+1) for h in ((a,c),(c,b)))
    return found


def audit(source, project, index=1):
    require(divided(F(0),F(0),F(0)) == (F(1,5),F(1,5)), "double contact")
    point = inputs(source,project,index)
    for direction in (False,True):
        result = (verify(point,direction) if index==1 else
                  verify(point,direction,34,(F(1,15),F(1,15),1)))
        print(f"U01_{index:04d}",int(direction),result,flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("record",type=Path)
    p.add_argument("project",type=Path,nargs="?",default=HERE.parent)
    p.add_argument("--index",type=int,choices=sorted(BOUNDS),default=1)
    args = p.parse_args()
    audit(args.record,args.project,args.index)

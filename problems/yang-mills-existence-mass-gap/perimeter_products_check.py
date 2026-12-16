"""Independent small checks for the perimeter density and cell code."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product


def mul(a,b):
    w,x,y,z=a
    t,p,q,r=b
    return (w*t-x*p-y*q-z*r,w*p+x*t+y*r-z*q,
            w*q+y*t+z*p-x*r,w*r+z*t+x*q-y*p)


def inv(a):
    return a[0],-a[1],-a[2],-a[3]


def fiber():
    Q=[tuple(x*int(i==j) for i in range(4)) for j in range(4) for x in (1,-1)]
    sums=defaultdict(int)
    triples=defaultdict(int)
    count=0
    for a,b,c,d in product(Q,repeat=4):
        hol=mul(mul(a,b),mul(c,d))
        z=2+hol[0]
        for sign in (1,-1):
            u,v=tuple(sign*x for x in a),tuple(sign*x for x in c)
            assert mul(mul(u,b),mul(v,d))==hol
            assert inv(v)==tuple(sign*x for x in inv(c))
        sums[a,c]+=z
        triples[a,b,c]+=z
        count+=1
    assert len(set(sums.values()))==len(set(triples.values()))==1
    return count


def code(p):
    out={}
    for n in range(4):
        width=8>>n
        for k in range(0,8,width):
            cell=tuple(range(k,k+width))
            parent=k//(2*width)*(2*width)
            low=min(p[parent:parent+2*width]) if n else 0
            weight=min(p[i] for i in cell)-low
            if weight:
                out[cell]=weight
    assert all(sum(v for c,v in out.items() if i in c)==p[i] for i in range(8))
    return out


def labels():
    groups=defaultdict(lambda:defaultdict(F))
    for y in range(3):
        p=[1+(x+y**2+1)%5 for x in range(8)]
        q=[1+(3*x+y+1)%4 for x in range(8)]
        pp,qq=code(p),code(q)
        for a,b in product(pp,qq):
            for x,z in product(a,b):
                groups[a,b][x,z,y]+=F((1+y)*pp[a]*qq[b],6*sum(p)*sum(q))
    assert sum(sum(m.values()) for m in groups.values())==1
    for (a,b),measure in groups.items():
        for y in range(3):
            vals={measure.get((x,z,y),F(0)) for x,z in product(a,b)}
            assert len(vals)==1
    return len(groups)


def geometry():
    tests=0
    for S in (1,2,3,4,7):
        for l in range(1,S+1):
            h=4*S+7
            coords=lambda w: [0]+list(range(2*w+2,h-2*w-1))
            for x,y in product(coords(S),coords(l)):
                if not x and not y:
                    continue
                first={(i,0) for i in range(S)}
                both={(i%h,j%h) for i in range(x,x+S) for j in (y,y+l)}
                assert not first&both
                for i,j in both:
                    assert all((i,(j+a)%h) not in first for a in (-1,1))
                tests+=1
    return tests


if __name__=='__main__':
    print(fiber(),'central fiber configurations,',labels(),'two-mark label pairs,',
          geometry(),'separated translated supports')

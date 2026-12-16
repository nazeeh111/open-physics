"""Rational controls on simultaneous path ensembles (standard library)."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product

def fan():
    counts=edges=wrong=0
    for v in (1,2,4,8,16,32,64):
        for a in (4*v,4*v+1,9*v+3):
            m=defaultdict(Q)
            for h in range(v):
                for side in (-1,1):
                    def axial(k):
                        return k if side==1 else a-k-1
                    def pos(k):
                        return k if side==1 else a-k
                    m[(0,axial(0),0)]+=Q(1,v)
                    u=1
                    while u<v:
                        y=(h*u)//v
                        y2=(2*h*u)//v
                        for c in range(u,2*u):
                            w=Q(1,v*u)
                            for x in range(u,2*u):
                                m[(0,axial(x),y if x<c else y2)]+=w
                            for z in range(y,y2):
                                m[(1,pos(c),z)]+=w
                        u*=2
                for x in range(v,a-v):
                    m[(0,x,h)]+=Q(1,v)
            assert all(0<w<=1 for w in m.values())
            assert sum(m.values())==a+v-1
            total=sum(w*w for w in m.values())
            assert total<=Q(a,v)+2+6*(v.bit_length()-1)
            assert m[(0,0,0)]==1 and m[(0,a-1,0)]==1
            wrong+=total>Q(a,v)
            counts+=1
            edges+=len(m)
    return counts,edges,wrong

def parents():
    ok=broken=0
    for l in (2,4,8,16,32):
        u=1
        while u<l:
            for a,x in product(range(2*u),range(-2*l,2*l)):
                if (x-a)%u:
                    continue
                def move(y,sign):
                    return y if (y-a)%(2*u)==0 else y+sign*u
                for z in (-1,1):
                    assert move(x+l,z)-move(x,z)==l
                    broken+=move(x+l,-z)-move(x,z)!=l
                    ok+=1
            u*=2
    assert broken
    return ok,broken

def profiles():
    n=bad=0
    for p in range(1,18):
        beta=2**(8*p)
        H=beta
        for r in range(p+1):
            R=2**r
            W=2**(4*p+r)
            q=2**((12*p+r)//2)
            assert Q(H*H*R*W,q**3)**2>=2**(4*p)*R
            for j in range(4*p+r+1):
                l=2**j
                assert Q(l*l,q*q)<=4*Q(l,beta)
                bad+=Q(l*l,beta)>4*Q(l,beta)
                n+=1
    return n,bad

def stages():
    n=0
    for a,w in product(range(4,99),range(1,40)):
        v=1
        while 2*v<=a//4:
            z=2*v
            assert z*(1+v.bit_length()+Q(a,v))<=2*a*(2+v.bit_length())
            v=z
            n+=1
        assert w*(1+v.bit_length()+Q(a,v))<=max(a,w)*(9+v.bit_length())
    return n

if __name__=="__main__":
    print("planar fans, supported edges, omitted arm losses",*fan())
    print("matched choices, failures of opposite signs",*parents())
    print("terminal profiles, failures with too short terminal",*profiles())
    print("direction exchanges",stages())

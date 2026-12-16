"""Exact controls on sparse counts, gradient homogeneity and twisted phases."""
from fractions import Fraction as Q
from itertools import product

def sparse():
    # (beta exponent, log exponent) for terms in the grid packet.
    n=(Q(1,2),-4)
    b=(-Q(1,2),Q(1,2))
    L=(0,1)
    add=lambda *x:tuple(map(sum,zip(*x)))
    times=lambda t,x:tuple(t*c for c in x)
    M=add(b,L)
    assert add(n,M,times(2,L))==(0,Q(-1,2))
    assert add(n,b,times(2,L))==(0,Q(-3,2))
    assert add(times(2,n),times(2,M),times(4,L))==(0,-1)
    terms=[add((1,0),times(2,b),times(-2,n)),
           add((1,0),M,times(2,b),L,times(-1,n)),
           add((1,0),times(2,M),times(2,b),times(5,L))]
    assert max(terms)==(-1,9)
    cases=0
    for p in range(1,33):
        beta=4**p
        n=2**p
        H=beta**42
        q=2**(3*p//2)
        R=q*(beta**8//q)
        assert beta**8//2<=R<=beta**8
        assert beta**2*(R+1)**3<=8*beta**26
        assert q**4<=beta**3
        assert R*beta**34<=H
        assert n*n*beta*beta*beta**6<=R*R
        assert n**4*beta**3<=beta**14
        cases+=1
    return cases,len(terms)

def bracket(x,y):
    return tuple(x[(i+1)%3]*y[(i+2)%3]-x[(i+2)%3]*y[(i+1)%3] for i in range(3))
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def gradient():
    tuples=list(product((-1,0,1),repeat=3))
    checks=sharp=0
    for x,y in product(tuples,repeat=2):
        z=bracket(x,y)
        V2=dot(z,z)
        gx,gy=bracket(y,z),bracket(z,x)
        assert dot(gx,x)+dot(gy,y)==2*V2
        G2=dot(gx,gx)+dot(gy,gy)
        assert G2*G2>=4*V2**3
        if V2:
            for k in (2,3,5,9):
                t=Q(1,k)
                scaled=tuple(t*v for v in x)
                scaled_y=tuple(t*v for v in y)
                w=bracket(scaled,scaled_y)
                assert dot(w,w)==t**4*V2
                assert bracket(scaled_y,w)==tuple(t**3*v for v in gx)
                sharp+=1
        checks+=1
    return checks,sharp

def phases():
    records=reversed_sign=0
    for q in range(2,9):
        for H in (4,8,12,16):
            for k in range(q):
                if H*k%q:
                    continue
                for x,y in product(range(H),repeat=2):
                    # D_k(x)=exp(-2 pi i k x/q) in integer phase units.
                    residual=(-k*x+k*((x+y)%H))%q
                    assert residual==k*y%q
                    assert (k*x-k*((x+1)%H))%q==(-k)%q
                    records+=1
                    reversed_sign+=residual!=(-k*y)%q
    assert reversed_sign
    return records,reversed_sign

if __name__=="__main__":
    print("sparse schedules and final exponent terms",*sparse())
    print("Lie gradients and homogeneous rescalings",*gradient())
    print("twist commutators and reversed-phase failures",*phases())

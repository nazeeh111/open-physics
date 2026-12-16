"""Small exact checks of the interface comparison. Standard library."""
from fractions import Fraction as Q
from itertools import product

def cauchy():
    good=wrong=0
    for d,l,r,s,b in product(range(-2,3),range(-3,4),range(-3,4),(-3,1,2),(1,3,5)):
        ld=Q(s*(l+r)*d-b*d*d,2)
        rd=-Q(b,2)*(d-Q(s*(l+r),2*b))**2
        loss=Q(s*s*(l*l+r*r),4*b)
        assert rd+loss-ld==Q(s*s*(l-r)**2,8*b)
        wrong+=rd+loss/2<ld
        good+=1
    assert wrong>0
    return good,wrong
def clock():
    good=wrong=0
    for t,r,h,m in product(range(8,65,3),range(1,9),range(1,6),range(1,5)):
        beta=t*t
        n=t*r
        s=Q(t,r*r)
        # Piecewise constant-velocity segment of unit duration, unit gradient.
        ke=Q(m*beta,2*r*n)
        pe=Q(m*n,r**3)
        assert 2*ke==pe==m*s
        d=Q(h**5,t*r)
        v=r**4*d
        assert m*v/r**3==m*r*d
        assert n*m*r*d/(m*s)==v
        wrong+=m*v/r**3<Q(m*r,t)
        good+=1
    assert wrong>0
    return good,wrong
def phases():
    n=bad=miss=0
    for q in range(2,110):
        for a in range(1,q):
            dist=Q(min(a,q-a),q)
            width=Q(1,8*q)
            assert dist-width>=Q(7,8*q)
            n+=1
            miss+=any((a*k)%q==0 for k in range(1,q))
            bad+=dist<=Q(2,q)
    assert miss and bad
    return n,miss,bad
if __name__=="__main__":
    print("completion identities, wrong half-losses", *cauchy())
    print("clock identities, wrong R-enhanced bounds",*clock())
    print("characters, non-neighbor collisions, loose-arc failures",*phases())

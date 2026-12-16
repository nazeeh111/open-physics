"""Exact overlap, mask, power and path controls for the revised pressure proof."""
from itertools import product
from fractions import Fraction as F
from random import Random

def masks():
    rng=Random(712)
    checks=defects=0
    for n,k in product(range(1,12),range(1,7)):
        # Rank-one positive semidefinite operator A=uu*, arbitrary partition.
        u=[rng.randint(1,9) for _ in range(n)]
        mask=[rng.randrange(k) for _ in u]
        blocks=[sum(t*t for t,c in zip(u,mask) if c==j) for j in range(k)]
        full=sum(t*t for t in u)
        assert sum(blocks)==full
        defects+=max(blocks)<full
        checks+=1
    assert defects>0
    return checks,defects

def weighted():
    # X=diag(a,b), Y=R diag(u,v) R^t with off-diagonal L=Y-X.
    # Verify the weighted overlap identity after arbitrary x truncation.
    checks=0
    for h,i,j,t in product(range(1,12),range(2,14),range(0,6),range(1,6)):
        c=F(1-h*h,1+h*h)
        s=F(2*h,1+h*h)
        u,v=F(i),F(j)
        a,b=u*c*c+v*s*s,u*s*s+v*c*c
        l=(u-v)*s*c
        m,n=F(i*i if a>=t else 0),F(i+j if b>=t else 0)
        lhs=m*(c*c*(u-a)**2+s*s*(v-a)**2)+n*(s*s*(u-b)**2+c*c*(v-b)**2)
        assert lhs==(m+n)*l*l
        checks+=1
    return checks

def powers():
    # Exponents in inverse beta. Larger numbers decay faster.
    r=F(1,4)
    sig=F(1,2)
    tau=F(1,3)
    ell=F(3,16)
    J=F(1,3)
    lost=[2*sig-2*r, 2*r, 2*tau, 3*tau/2, 3*tau/4+sig/2,
          2*sig-3*tau/2, 2*sig-r, 3*ell, 2*J, 3*J/2]
    assert all(x>=sig for x in lost)
    assert 5*ell/2<sig and 5*J/2<=1
    assert 3*r/2<sig and 2*r-3*tau/2==0
    return len(lost)

def lifted():
    # Weighted unit faces sorting random lifted walks, keeping time order.
    checks=hw=0
    rng=Random(78)
    for H,R in product(range(2,8),range(1,8)):
        for k in range(5):
            raw=[rng.choice((-4,-3,-2,-1,1,2,3,4)) for _ in range(3*k)]
            raw+= [-x for x in raw]+[3]*(R*k)+[1]*(H*(k%2))
            rng.shuffle(raw)
            def times(p):
                t=[0]
                for x in p:
                    if abs(x)==4:
                        t.append(t[-1]+x//4)
                return t
            start=times(raw)
            count=0
            for a in range(len(raw)):
                for b in range(1,len(raw)-a):
                    if abs(raw[b-1])>abs(raw[b]):
                        raw[b-1],raw[b]=raw[b],raw[b-1]
                        count+=1
            assert count<=len(raw)**2 and times(raw)==start
            assert sum(x for x in raw if abs(x)==3)==3*R*k
            assert sum(x for x in raw if abs(x)==1)==H*(k%2)
            hw+=k%2
            checks+=1
    return checks,hw

if __name__=="__main__":
    print("rank-one masks and maximum errors",masks())
    print("truncated weighted overlap identities",weighted())
    print("threshold power conditions",powers())
    print("lifted sorts and H-winding exceptions",lifted())

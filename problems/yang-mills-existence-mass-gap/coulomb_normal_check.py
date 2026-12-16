"""Scalar-symbol test of truncated Green score coefficients and norm losses."""
from fractions import Fraction as F
from itertools import product

def normal():
    n=wrong=quartic=0
    for a,c,w,d,G in product([F(1,2),F(2,3),F(3,4)], [F(-1),F(1,2)],
                            [F(1),F(-2)],[F(1),F(2),F(3)],[F(0),F(1,10),F(1,3)]):
        # transverse reduction D*D=d², C(a)=c a², V4(a)=a⁴.
        Q=1-d*d*G
        Qp=2*Q-Q*Q
        C1=2*c*a
        V2=12*a*a
        z1=d*G*C1*w
        z2=d*d*G*G*C1*d*w/2
        z3=d*d*G*G*V2*w/3
        term=(d*d*a+3*d*c*a*a+4*a**3)*w
        rhs=Q*d*a*C1*w+Qp*a*C1*d*w/2+Qp*a*V2*w/3
        assert term-d*d*a*(w+z1+z2+z3)==rhs
        wrong+=term-d*d*a*(w+z1+z3)!=rhs
        quartic+=term-d*d*a*(w+z1+z2)!=rhs
        n+=1
    return n,wrong,quartic
def orders():
    count=0
    for k in range(80):
        for h in range(k+1):
            for j in [1,2]:
                ell=k+h
                last=0 if j==1 else 1
                # last=1 pays a reciprocal scale, or one factor of B
                # bounded by a reciprocal scale.
                assert max(ell+j-2,0)<=ell+last
                if ell>=2:
                    assert max(ell+j-4,0)<=ell+last-2
                count+=1
    return count
def powers():
    A=F(498,1000)
    b=F(-1,2)
    r=F(420,1000)
    assert (A+b)*3001 < -4
    assert 2*b+F(7,2)*r-A<0
    assert A-F(3,2)*r<0
    # scale window.
    for s in range(420,499):
        z=F(s,1000)
        assert z+b<0 and 1+2*(b-z)+2*z==0
        assert 2*(b-z)+4*z<0
    return (A+b)*3001,2*b+F(7,2)*r-A
if __name__=='__main__':
    print('Green score identities and omitted cubic or quartic failures',normal())
    print('trace and column powers',orders())
    print('Neumann remainder and tilt exponents',powers())

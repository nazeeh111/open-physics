"""Independent algebraic controls for the spatial gradient estimate."""
from fractions import Fraction as F
from itertools import product


def profile(d):
    # Dimensionless radial integral for |k|^-2 at cutoff 2.
    assert d>2
    return F(2**(d-2),d-2)


def concentration(n):
    # Tuples of i.i.d. integers chosen uniformly from {-1,0,1}.
    # This is an exact discrete control of the centered-sum argument,
    # not itself the continuum example.
    mass={0:1}
    for step in range(1,n+1):
        old=mass
        mass={i:sum(old.get(i+j,0) for j in (-1,0,1))
              for i in range(-step,step+1)}
        assert all(mass[j]>=mass[j+1] for j in range(step))
        z=sum(mass.get(i,0) for i in range(-2,3))
        prev=sum(old.get(i,0) for i in range(-2,3))
        assert z<=3*prev
        for k in (-1,0,1):
            both=sum(old.get(i,0) for i in range(-2,3) if abs(i+k)<=2)
            assert both*2>=prev
        assert sum(mass.values())==3**step


def discriminant():
    # q(t)=a+b t+c t²/2 serves as the Taylor upper bound.
    count=0
    for a,b,c in product(range(8),range(-12,13),range(1,12)):
        t=F(-b,c)
        assert (a+b*t+c*t*t/2>=0)==(b*b<=2*a*c)
        count+=1
    return count


if __name__=="__main__":
    assert [profile(d) for d in (3,4,5)]==[F(2),F(2),F(8,3)]
    print(discriminant(), "discriminant checks and 3 radial shell controls passed")
    concentration(100)
    print("100 finite centered-sum bounds passed")

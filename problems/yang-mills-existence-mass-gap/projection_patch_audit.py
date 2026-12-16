"""Projection and frozen-mark finite controls."""
from itertools import product, combinations
from fractions import Fraction as F

# Every nonempty lifted set, including those with zero terms.
pcount=0
for k in range(2,9):
    x=[F((j*j+3*j)%7,9) for j in range(k)]
    total=F()
    for n in range(1,k+1):
        for sub in combinations(x,n):
            v=F(1)
            for t in sub:v*=t
            total+=v
    prodF=F(1)
    for t in x: prodF*=1+t
    assert prodF-1==total
    for j in range(2**k):
        good=[bool(j&(1<<i)) for i in range(k)]
        for noise in (False,True):
            indicators=[not noise or not all(good),noise and all(good)]
            assert sum(indicators)==1
            pcount+=1
print("projected mark constraints",pcount)
# On a tame box compare predicted sheets following an x-time wrap.
tests=wrong=0
for R,k in product((8,9,12,30),range(2,7)):
    L=1000*R
    for center in (1,L-1,L-16*R*8,L-5*R):
        supp=[center+16*R*i for i in range(9)]
        assert len(supp)<L/(100*R)
        lo,hi=min(supp)-3*R,max(supp)+3*R
        assert hi-lo<L
        for i in supp:
            for meeting in (i-2,i,i+2):
                j=meeting+R
                assert lo<=j-R-1<=j+R+1<=hi
                for dx in range(-R-1,R+2):
                    sh=((j//L)+((j%L+dx)//L))%k
                    assert sh==((j+dx)//L)%k
                    wrong+=sh!=0
                    tests+=1
assert wrong
print("collar lift checks",tests,"fixed-sheet failures",wrong)
# Exact algebraic check of the sharper two-projection quadratic
# after moving the x term and squaring when the left side is nonnegative.
n=0
for H,D,u,v in product(range(1,8),range(8),range(8),range(8)):
    I=u*u
    x=F(v,4)
    if I>H+2*D or x*x>H: continue
    z=H+2*D-I
    if int(z**.5)**2!=z: continue
    b=int(z**.5)
    if H-x*b<0: continue
    P=(H-x*b)**2-(H-x*x)*I
    assert (H+2*D)*P==((H+2*D)*x-H*b)**2-2*D*H*I
    n+=1
print("exact projection discriminants",n)

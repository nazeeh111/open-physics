"""Rational checks for the two comparisons in the final section of the article."""
from fractions import Fraction as F
from itertools import product


def need(v):
    if not v:
        raise ArithmeticError('comparison failed')


def comparisons():
    coordinates = [F(j,8) for j in range(-12,13)]
    heights = [F(0)]+[F(1,1<<j) for j in (0,1,2,3,5,8,13,21,34,55)]
    count=0
    for dx,b,h in product(coordinates,heights,heights):
        cutoff=max(h*h,dx*dx+b*b)
        downward=dx*dx+(b+h)**2
        need(cutoff<=downward<=4*cutoff)
        # Half sum of the two reflected logs uses the geometric mean.
        need(downward*(dx*dx+(b-h)**2)==(dx*dx+b*b+h*h)**2-4*b*b*h*h)
        count+=1
    print('downward and reflected comparisons',count)


def chords():
    # The proof uses 8/3 < e < 3 and the continuous inequalities
    # 1-x^4 >= 1-|x|, and sup t exp(-t) = 1/e.
    for b in range(20,61):
        n=2**b
        N=(n-2)//2
        need(3*(F(30,8*N)+F(1,n*n))<F(35,n))
        need(F(3*35,2*n)<F(1,10000))
        need(F(2*N,3)+F(2,2+F(1,n**4))>=F(n,4))
    print('two-end obstruction degrees',41)


def vertical():
    # At a nonreal test w=-iv the exterior factor is 5+2v+v^2.
    # Symmetrization cancels its linear term exactly.
    for j in range(1,101):
        v=F(1,2**j)
        d=5+2*v+v*v
        r=5-2*v+v*v
        need(d*r==25+6*v*v+v**4)
        need(d*r<=25+7*v*v)
        need(1-F(5)/d>=v/4)
    print('symmetrization and lower inequalities',100)


if __name__=='__main__':
    comparisons()
    chords()
    vertical()

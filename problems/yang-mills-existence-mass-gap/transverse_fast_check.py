"""Rational checks of first Hermite compression and unit velocity brackets."""
from fractions import Fraction as F
from itertools import product


def cross(a,b):
    u,v,w=a
    x,y,z=b
    return v*z-w*y,w*x-u*z,u*y-v*x


def scale(k,a):
    return tuple(k*x for x in a)


def add(a,b):
    return tuple(x+y for x,y in zip(a,b))


def minus(a,b):
    return tuple(x-y for x,y in zip(a,b))


def main():
    counts = dict(brackets=0, signs=0, wick=0, trace=0, symbol=0)
    e=((1,0,0),(0,1,0),(0,0,1))
    for b,c,y in product(e,e,product(range(-2,3),repeat=3)):
        coeff = minus(minus(cross(add(y,c),b),cross(y,b)),
                      minus(cross(add(y,b),c),cross(y,c)))
        assert coeff==scale(-2,cross(b,c))
        counts["brackets"]+=1
        counts["signs"]+=coeff!=scale(2,cross(b,c))
    # Uniform covariance C on a momentum block, marked form M real symmetric.
    # Linear first Hermite normalization divides the fourth moment by C.
    for n,t,d in product((2,3,4),(1,3,7),(2,5)):
        C=F(t,d)
        M=[[((i+j+t)*(2*i+2*j+1)%7)-3 for j in range(n)] for i in range(n)]
        trace=sum(M[i][i] for i in range(n))
        for i,j in product(range(n),repeat=2):
            K=sum(M[a][b]*(int(i==j and a==b)+int(i==a and j==b)+int(i==b and j==a))
                  for a,b in product(range(n),repeat=2))
            assert K*C/2 == C*M[i][j] + C*trace*int(i==j)/2
            counts["wick"]+=1
            counts["trace"]+=K*C/2 != C*M[i][j]
    # Pythagorean coordinates on the unit circle. Check speed against one.
    for a,b,c in ((3,4,5),(5,12,13),(7,24,25)):
        for triple in product((0,1,2),repeat=3):
            x=[(F(0),F(a*a,c*c),F(b*b,c*c))[i] for i in triple]
            L=sum(x)
            if not L:
                continue
            v2=sum(y*(1-y) for y in x)/(L*(1+L))
            assert 0<=v2<1
            counts["symbol"]+=1
    assert counts["trace"]>0 and counts["signs"]>0
    print(counts)


if __name__=="__main__":
    main()

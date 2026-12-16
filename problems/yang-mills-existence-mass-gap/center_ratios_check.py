"""Exact finite circulant tests of the two-time subtraction and reset argument."""
from fractions import Fraction as F
from itertools import product


def conv(x, y):
    n = len(x)
    return [sum(x[j]*y[(i-j)%n] for j in range(n)) for i in range(n)]


def sub(x,y):
    return [u-v for u,v in zip(x,y)]


def power(x,n):
    z = [F(i==0) for i in range(len(x))]
    while n:
        if n%2:
            z = conv(z,x)
        x = conv(x,x)
        n //= 2
    return z


def mass(x):
    return sum(map(abs,x))


def test_coefficients(q,d):
    identity = power([0]*q,0)
    lap = [2*u-v-w for u,v,w in zip(identity,identity[1:]+identity[:1],identity[-1:]+identity[:-1])]
    p = F(1,2**(3*d))
    eta = F(1,2**d)
    n = 2**(d-2)
    P = sub(identity,[p*u for u in lap])
    B = [(1-eta)*u+eta*F(1,q) for u in identity]
    A = conv(conv(B,B),power(P,n))
    A2 = conv(A,power(P,n))
    D = sub(A,A2)
    assert sum(D)==0
    assert D[1]==D[-1]<0
    assert mass(sub(D,[-D[1]*x for x in lap])) <= 32*n*p*(-D[1])
    assert abs(-D[1]-n*p) <= 5*eta*n*p
    # A single matrix with the identity subtracted retains the observation error.
    A0 = sub(identity,A)
    assert mass(sub(A0,[-A0[1]*x for x in lap])) > F(1,3)*(-A0[1])
    return True


def test_reset(q,n):
    p = F(1,4*q)
    r = [p]*(q-1)
    r.append(1-(q-1)*p)
    r = r[-1:]+r[:-1]
    # The stationary cycle plus a binary internal mark of law 1/5,4/5.
    # Under comparison steps, the mark is reset given the current label.
    law = [F(1,5),F(4,5)]
    total = F(0)
    for prefix in product(range(q),repeat=n):
        c = F(1)
        for a,b in zip(prefix,prefix[1:]):
            c *= r[(b-a)%q]
        total += c
        assert sum((c*h)**2/h for h in law)==c*c
    assert total==q
    return True


if __name__=='__main__':
    tests = sum(test_coefficients(q,d) for q in range(4,10) for d in range(5,10))
    resets = sum(test_reset(q,n) for q in range(2,7) for n in range(1,6))
    print(tests,'exact two-time differences and rejected single-time formulas,',resets,'prefix totals')

"""Rational controls for the angular Hilbert transforms and signed comparison."""
from fractions import Fraction as Q
from math import comb, pi, sqrt

COEFF = (17835,5548,2068,1172,604,387,210,135,67,40,14,7)


def add(*ps):
    out = [Q(0)]*max(map(len,ps))
    for p in ps:
        for j,v in enumerate(p):
            out[j] += v
    while len(out)>1 and out[-1]==0:
        out.pop()
    return out


def scale(p,k):
    return [v*k for v in p]


def mul(p,q):
    return add(*([Q(0)]*j+scale(q,v) for j,v in enumerate(p)))


def dstar(poly):
    # Arcsine moments in y=u².
    moments = [Q(comb(2*j,j),4**j) for j in range(len(poly))]
    answer = [sum(poly[i]*moments[i-j-1] for i in range(j+1,len(poly)))
              for j in range(len(poly)-1)]
    return add(answer,[Q(0)])


def evalpoly(p,x):
    result = Q(0)
    for v in reversed(p):
        result = x*result+v
    return result


def polynomial_checks():
    # T_{2k}(sqrt(s)) = T_k(2s-1).
    T, U = [[Q(1)], [Q(-1),Q(2)]], [[Q(1)], [Q(-2),Q(4)]]
    for seq in (T,U):
        while len(seq)<=49:
            seq.append(add(mul(seq[-1],[-2,4]),scale(seq[-2],-1)))
    assert dstar(T[0]) == [0]
    for k in range(1,len(T)):
        assert dstar(T[k])==scale(U[k-1],2)
    for j in range(1,13):
        P = [v*(1+2*i) for i,v in enumerate(T[4*j])]
        Qpoly = add(mul(P,[1,-1]),mul(T[4*j],[0,-1]))
        trig = add(scale(T[4*j-1],2*j-Q(1,2)), scale(T[4*j+1],-2*j-Q(1,2)))
        assert Qpoly == trig
    V = 1 + sum((4*j-1)*Q(v,10**6) for j,v in enumerate(COEFF,1))
    assert V == Q(1167737,10**6)
    assert 1+Q(11,7)*V < Q(2836,1000)
    return len(T)+12


def kernel_checks():
    count = 0
    for a in (Q(7,10),Q(4,5),Q(19,20),Q(1)):
        for d in (Q(1,4000),Q(1,50),Q(1,8)):
            k = lambda x: a*a/(a*a-x*x)
            kd = lambda x: (a-d)**2/((a-d)**2-(x-d)**2)
            A = 1 - d/a
            W = lambda x: (a-d)*d/((a+x)*(a+x-2*d))
            assert A*k(d)+W(d)==1
            for j in range(1,96):
                x=d+j*Q(1,37)
                if x==a: continue
                assert kd(x)==A*k(x)+W(x)
                assert W(x)>W(x+Q(1,37))
                count += 1
    return count


def sign_check():
    # No angular mode: Q=1-2u², D*(Q)=-2. The integral of
    # K_0 Q/(ν sqrt(1-u²)) has a direct non-PV evaluation after
    # subtracting the constant residue. Its value is +π s ν.
    count=0
    for i in range(2,99):
        s=Q(i,100)
        nu=sqrt(float(1-s))
        p=[1,-2]
        assert dstar(p)==[-2]
        L=1+pi*float(s)*nu*float(evalpoly(dstar(p),s))/2
        assert L < 1 and abs(L-(1-pi*float(s)*nu)) < 1e-14
        count += 1
    return count


if __name__=='__main__':
    print(polynomial_checks(),'exact arcsine transform and angular identities')
    print(kernel_checks(),'exact shifted-kernel comparisons')
    print(sign_check(),'constant-mode sign controls')

"""Rational checker for cubic Gaussian designs with a common maximum.

With k=m/3, every stored triple specifies a pair of conjugate-modulus
measurements at opposite arguments. The caller supplies m and tau.
The returned threshold is sufficient for an exact minimum of 1-eta.
No proposal iteration or polynomial root finding is used here.
"""
from fractions import Fraction as Q
from math import ceil, factorial
from check import controls, cosine_bound, evaluate, insist, multiply, nat, rational


def response(m,proof):
    """Return integer numerator coefficients in x^2 and the denominator exponent."""
    insist(nat(m,6)%6==0, "degree not divisible by six")
    insist(type(proof) is dict and set(proof)=={"bits","roots"}, "filter fields")
    bits = nat(proof["bits"],1)
    rows = proof["roots"]
    insist(type(rows) is list and len(rows)==m//6, "row count")
    d = 1 << bits
    P = [1]
    for row in rows:
        insist(type(row) is list and len(row)==3, "triple")
        h = [1]
        for j,pair in enumerate(row):
            insist(type(pair) is list and len(pair)==2, "complex pair")
            a,b = pair
            insist(type(a) is int and type(b) is int and b!=0, "nonreal numerator")
            # |1 - (a+i b)x/d|^2, with the opposite sign on the last two.
            h = multiply(h,[d*d, (2 if j else -2)*a*d, a*a+b*b])
        insist(h[0]==d**6 and h[1]==0, "stationarity")
        coeffs,_ = controls([-v for v in h[2:]])
        insist(min(coeffs)>=0, "origin maximum")
        pair = multiply(h,[(-1)**j*x for j,x in enumerate(h)])
        insist(not any(pair[1::2]), "lost reflection")
        P = multiply(P,pair[::2])
    bits *= 2*m
    insist(len(P)==m+1 and P[0]==1<<bits and P[m]>0, "response degree")
    return P,bits


def weight_lower(tau,j):
    """Any approximation of degree less than 2*j has at least this error."""
    tau = rational(tau)
    insist(tau>0 and nat(j,1)>0,"weight parameters")
    h = ceil(tau)
    return (1-tau/(2*h))**h*(tau/4)**j/factorial(j)


def audit(m,tau,proof):
    tau = rational(tau)
    insist(tau>0, "Gaussian parameter")
    P,B = response(m,proof)
    # Floor the exact dyadic coefficients. The resulting loss on [-1,1]
    # is at most m*x^2/2^b, since the constant coefficient is unchanged.
    b = min(B,proof["bits"]+16)
    order = 2*m+8
    v = [Q(0)]*(2*order+1)
    for j in range(order+1):
        x = Q(P[j] >> (B-b),1<<b) if j<=m else Q(0)
        v[2*j] = x-(-tau)**j/factorial(j)
    rem = Q(m,1<<b)+tau**(order+1)/factorial(order+1)
    insist(not v[0] and not v[1], "constant")
    high = cosine_bound(v)+rem
    low = max(Q(0), max(abs(evaluate(v,t)) for t in (1,Q(1,2),Q(1,4)))-rem)
    quotient = cosine_bound(v[2:])+rem
    # f=exp(-tau*x^2) obeys 1-f >= tau*x^2/(1+tau). To scale by
    # 1-eta it suffices that (1-eta)|P-f| <= eta*(1-f).
    eta = quotient/(quotient+tau/(1+tau))
    insist(0<=low<=high and low<=quotient and 0<eta<1, "error bounds")
    return dict(raw_low=low,raw_high=high,quotient=quotient,threshold=eta,
                cap_two=weight_lower(tau,2*(m//3)+1))


def optimum(m,tau,eta,proof):
    eta = rational(eta)
    insist(0<eta<1, "tolerance")
    result = audit(m,tau,proof)
    insist(eta>=result["threshold"], "insufficient tolerance")
    # P(0)=1 and every local squared modulus has norm one.
    # At x=0 every possible response needs multiplier >=1-eta.
    return 1-eta, result["cap_two"]>eta

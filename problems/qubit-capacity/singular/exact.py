"""Exact checks for the inverse-length paper. No nonstandard dependencies."""
from fractions import Fraction as F
from math import factorial


def atan_partial(x, terms):
    return sum((-1)**k * x**(2*k+1)/(2*k+1) for k in range(terms))


def integral_bound():
    """Left rectangles with rational polynomial bounds and exact upward rounding."""
    # Machin's identity and the alternating-series test.
    pi_lo = F(314159,100000)
    assert 16*atan_partial(F(1,5),6)-4*atan_partial(F(1,239),3) > pi_lo
    # Tail starting at 1/12! bounded by a geometric sum.
    e_hi = F(2718282,1000000)
    assert sum(F(1, factorial(j)) for j in range(12))+F(13,12*factorial(12)) < e_hi
    env_lo = 1/(2*e_hi**4) + 1/(12*e_hi**8)

    scale = 10**20
    grid = 4096
    total = 0
    for j in range(2*grid):
        # Lower bound exp(3.7(1+u^2)) and cosh(pi u/2) in units of 1/scale.
        numer = 37*(grid**2+j**2)
        denom = 10*grid**2
        cnum = 314159*j
        cden = 200000*grid
        exp_term = exp_lo = scale
        cosh_term = cosh_lo = scale
        for k in range(1,33):
            exp_term = exp_term*numer//(denom*k)
            exp_lo += exp_term
        for k in range(1,11):
            cosh_term = cosh_term*cnum*cnum//(cden*cden*(2*k-1)*(2*k))
            cosh_lo += cosh_term
        numerator = scale**3*grid**2
        denominator = (grid**2+j**2)*exp_lo*cosh_lo
        total += (numerator + denominator - 1)//denominator
    # Beyond 2 use u^2 >= 4+4(u-2), then e^(-18.5)<2^(-18).
    rec_hi = F(total,scale*grid) + F(5,74*2**18)
    assert rec_hi < F(9169,1000000)
    assert env_lo > F(9185,1000000)
    print(f'Receiver upper sum integer {total}')
    print(f'Receiver < 0.009169 and environment > 0.009185 (nats).')


def identities():
    # The degree-two comparison in the receiver lemma after the moment bound.
    # The scalar square controls the absolute value of the mixed term.
    for base in [1, 2, 3, 5, 8, 13, 21, 34]:
        q = F(base, 10000)
        p = 1-q
        b = F(3*base,1000)
        assert p-2*b*b/p > 0 and (p-2*b*b/p)*p/2 >= q*q
        for a in range(-3,4):
            for d in range(-3,4):
                assert 4*q*q*a*a/p + p*d*d/4 - 2*q*a*d == (4*q*a-p*d)**2/(4*p)
        for ell in [F(0), F(1,10**10), F(1,3), F(1,2), F(3,4), F(1)]:
            for t in [F(1,1000), F(1,10), F(1), F(32), F(10**12)]:
                u = 1/(1+t*ell)-1/(1+t)
                j = ell*(1-ell)/((1+t)*(1+t*ell))
                assert j == ell/(1+t)-ell**2/(1+t*ell)
                assert ell*u**2/t == j*t*(1-ell)/((1+t)*(1+t*ell))
                assert 0 <= ell*u**2/t <= j


def masks():
    """Check set counting and the weighted midpoint allocation with unequal flips."""
    for n in range(1,7):
        count = 2**n
        q = [F(2*i+1,1000) for i in range(n)]
        h = sum(q)
        Q, w = [], []
        for f in range(count):
            mass = prob = F(1)
            for i,qi in enumerate(q):
                flipped = (f>>i)&1
                mass *= qi if flipped else 1
                prob *= qi if flipped else 1-qi
            Q.append(mass)
            w.append(prob)
        assert sum(w)==1
        for D in range(count):
            degree = D.bit_count()
            for f in range(count):
                real_diff = D^f
                outside = f & ~D
                ratio = w[f]*Q[real_diff]/w[D]
                assert ratio <= 2**outside.bit_count() * Q[outside]**2
            for k in range(1,degree+1):
                res = sum(w[f]*Q[D & ~f] for f in range(count) if (D & ~f).bit_count()==k)
                assert res <= (2**degree)*Q[D]
        for k in range(2,n+1):
            budget = [F(0)]*count
            for D in range(count):
                if D.bit_count()!=k:
                    continue
                s = k//2
                first = sum([1<<j for j in range(n) if (D>>j)&1][:s])
                last = D^first
                budget[first] += Q[last]/(2*h**(k-s))
                budget[last] += Q[first]/(2*h**s)
            assert max(budget) <= 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Use Python with assertions enabled.')
    integral_bound()
    identities()
    masks()
    print('All exact checks passed.')

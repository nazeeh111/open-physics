"""Exact controls for the matrix estimate and both boost scalings."""
from fractions import Fraction as F
from random import Random

rng = Random(0x4B9498)


def prefix(d):
    lam = sorted((rng.randrange(-32, 33) for _ in range(d)), reverse=True)
    y = [[rng.randrange(32) for _ in range(d)] for _ in range(d)]
    u = [max(lam[i]-lam[i+1]-1, 0) for i in range(d-1)]
    wt = [[(lam[i]-lam[j]-1)**2*y[i][j] for j in range(d)]
          for i in range(d)]
    # y[i][j] denotes a squared modulus.  Choose an upper bound for
    # half the diagonal commutator errors, then test every prefix.
    diag = [sum(y[i][j]-y[j][i] for j in range(d)) for i in range(d)]
    e2 = max(abs(2*lam[i]-diag[i]) for i in range(d))
    assert sum(2*x-e2 for x in lam) <= 0
    s2 = lhs = rhs = 0
    for i in range(d-1):
        s2 += 2*lam[i]-e2
        lhs += s2*u[i]**2
        rhs += sum(wt[i])
        assert lhs <= rhs
        for j in range(i+1, d):
            assert sum(x*x for x in u[i:j]) <= (lam[i]-lam[j]-1)**2


def spin(d, t):
    j = F(d-1, 2)
    err = j*(t**3-t)
    val = err+t**2*j
    excess = val-j-err
    assert excess == err/t
    assert 4*excess**3 >= min(err**3, (d-1)*err**2)
    assert excess <= err
    assert excess**3 <= 18*(d-1)*err**2
    for r in range(1,d+1):
        # Raising matrix t L_+ has squared entry t² r(d-r).
        diagonal = t*t*(r*(d-r)-(r-1)*(d+1-r))
        assert diagonal == 2*t*t*(j+1-r)
        assert diagonal-2*(err+t*t*(j+1-r)) == -2*err


def boost(n):
    # cosh and sinh at n log 2. Commuting scalar shifts saturate e=m.
    c = F(4**n+1, 2**(n+1))
    s = F(4**n-1, 2**(n+1))
    assert c*c-s*s == 1
    b, e = 7, -7
    plus, minus = c*b+s*e, c*b-s*e
    assert plus == F(7, 2**n) and minus == 7*2**n
    assert (plus+minus)/(2*c) == b and (plus-minus)/(2*s) == e
    # Noncommuting limit c sigma_x, c sigma_y, 0. Third defect alone
    # has norm 2 c², overshooting every m + constant asymptotically.
    assert 2*c*c/c >= 2**n


if __name__ == "__main__":
    for _ in range(320):
        prefix(rng.randrange(2, 35))
    for d in range(2, 34):
        for r in range(32):
            spin(d, 1+F(2**r, 97))
    for n in range(1, 81):
        boost(n)
    print("320 exact prefix tables, 1024 spin triples, 80 two-sign boosts passed")

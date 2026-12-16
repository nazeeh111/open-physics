"""Rational checks for the clamped Hodge identities on a scalar complex."""
from fractions import Fraction as Q
from itertools import product


def greens(k, a, source):
    # Solve (T_0 + a) v = source with zero end values.
    diag = [Q(2)+a]*(k-1)
    rhs = list(source)
    for t in range(1, k-1):
        diag[t] -= 1/diag[t-1]
        rhs[t] += rhs[t-1]/diag[t-1]
        assert diag[t] > 0
    u = [Q(0)]*(k+1)
    for t in reversed(range(1, k)):
        u[t] = (rhs[t-1]+u[t+1])/diag[t-1]
    return u


def check(k, d, D, E, h1, h2):
    P = D*D+d*d+h1
    M = D*D+E*E+h2
    a,b = Q(2,3),Q(4,7)
    u = greens(k, P, [a]+[Q(0)]*(k-2))
    u[0] = a
    w = [-d*sum(u[t+1:k]) for t in range(k)]
    j = [u[t+1]-u[t]-d*w[t] for t in range(k)]
    y = [Q(3*t-2*t*t, 9) for t in range(k+1)]
    assert j[-1] == -u[-2]
    for t in range(1, k):
        assert j[t]-j[t-1] == (D*D+h1)*u[t]
    cross = sum((y[t+1]-y[t])*j[t] for t in range(k))
    cross += sum(D*D*y[t]*u[t] for t in range(1, k))
    assert cross == -y[-1]*u[-2]-h1*sum(y[t]*u[t] for t in range(1,k))
    e0 = sum(x*x for x in j)+sum((D*x)**2 for x in u[1:])
    ebase = -a*j[0]-sum(d*x*z for x, z in zip(j,w))
    err1 = h1*sum(x*x for x in u[1:])
    assert e0 == ebase-err1
    left = sum(D*x for x in u[1:])
    r = greens(k, M, [D*a]+[Q(0)]*(k-2))
    h = E*E-d*d+h2-h1
    v = greens(k, M, [h*D*x for x in u[1:k]])
    z = greens(k, M, [b]*(k-1))
    assert b*left == b*sum(r+v)
    assert b*sum(v) == sum(z[t]*h*D*u[t] for t in range(1,k))
    return bool(err1), bool(b*sum(v)), bool(h1*sum(y[t]*u[t] for t in range(1,k)))


if __name__ == "__main__":
    rows = [check(k,Q(1,4),Q(1,3),Q(1,5),Q(h1,9*k*k),Q(h2,11*k*k))
            for k,h1,h2 in product(range(2,12),(-1,0,1),(-1,0,1))]
    defects = tuple(sum(row[i] for row in rows) for i in range(3))
    assert min(defects) > 0
    print(len(rows), "clamped identities verified, omission controls", defects)

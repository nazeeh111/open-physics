"""Rigorous upper bounds on log partition functions of small spin windows."""
from fractions import Fraction as Q
from math import ceil, log, lcm

import numpy as np

# ln 2 < 0.693148, also checked by the scalar Taylor routine in the tests.
LOG2_UP = Q(693148, 10**6)


def log_up(x):
    """Upper bound using a finite sum with positive Taylor coefficients."""
    if x <= 0:
        raise ValueError("log requires positive argument")
    if x <= 1:
        return Q(0)
    q = Q(ceil(log(float(x))*100000)+1, 100000)
    term = s = Q(1)
    for i in range(1, 110):
        term *= q/i
        s += term
    if q < 0 or s < x:
        raise ArithmeticError("Taylor check failed")
    return q


def checked_square(a, scale):
    """ceil(a @ a / scale), with a proof the uint64 operations cannot wrap."""
    if a.dtype != np.uint64 or a.ndim != 2 or a.shape[0] != a.shape[1]:
        raise TypeError("unsigned square matrix required")
    if not (1 <= scale < 2**63) or len(a)*int(a.max())**2 + scale - 1 >= 2**64:
        raise OverflowError("matrix power needs more headroom")
    return (a@a + np.uint64(scale-1))//np.uint64(scale)


def matrices(bonds, rungs, field):
    """Exact integer matrices for beta H in the Marshall basis, all sectors."""
    n = len(rungs)
    if len(bonds) != n-1 or not 1 <= n <= 5 or min([*bonds,*rungs]) < 0:
        raise ValueError("invalid antiferromagnetic window")
    edges = [(2*i+j, 2*i+j+2, w) for i,w in enumerate(bonds) for j in (0, 1)]
    edges += [(2*i, 2*i+1, w) for i,w in enumerate(rungs)]
    d = lcm(*[4*w.denominator for w in [*bonds, *rungs, field]])
    for m in range((n if field == 0 else 2*n)+1):
        basis = [x for x in range(1<<(2*n)) if x.bit_count() == m]
        labels = {x:i for i,x in enumerate(basis)}
        a = np.zeros((len(basis), len(basis)), dtype=object)
        for i,x in enumerate(basis):
            diag = int(field*d)*(n-m)
            for s,t,w in edges:
                c = int(w*d)//4
                if ((x>>s)^(x>>t))&1:
                    diag -= c
                    a[i, labels[x^(1<<s)^(1<<t)]] -= 2*c
                else:
                    diag += c
            a[i,i] = diag
        yield d, a, (2 if field == 0 and m < n else 1)


def log_partition(bonds, rungs, field, shift=None, k=12):
    """Round up tr exp(-beta H). Couplings already include inverse temperature.

    The scalar polynomial 1-x+x^2 dominates exp(-x) for |x| <= 1/2.
    Verify its matrix has nonnegative entries before rounding up.
    """
    blocks = list(matrices(bonds, rungs, field))
    scale, count = 1<<26, 1<<k
    if shift is None:
        # Just for numerical range. The inequality holds at any checked shift.
        shift = Q(ceil(max(-np.linalg.eigvalsh(a.astype(float))[0]/d
                           for d,a,_ in blocks)*100), 100)
    total = 0
    for d,a,mult in blocks:
        x = a*shift.denominator
        x[np.diag_indices(len(a))] += d*shift.numerator
        div = d*shift.denominator*count
        if 2*max(sum(map(abs,row)) for row in x) > div:
            raise ArithmeticError("outside Taylor bound")
        # Integer square of a sparse matrix, including the shift.
        p = -div*x
        p[np.diag_indices(len(x))] += div**2
        for i in range(len(x)):
            for j in np.flatnonzero(x[i]):
                p[i] += x[i, j]*x[j]
        if min(p.flat) < 0:
            raise ArithmeticError("nonpositive entry in comparison")
        up = (p*scale + div**2 - 1)//(div**2)
        if max(up.flat) >= 2**64:
            raise OverflowError("matrix scale too large")
        y = up.astype(np.uint64)
        for _ in range(k):
            y = checked_square(y, scale)
        total += mult*sum(map(int, np.diag(y)))
    return shift+log_up(Q(total, scale))

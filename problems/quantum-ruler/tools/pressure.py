"""Finite-ring pressure certificates. Couplings are positive rational numbers.

A floating diagonalization merely proposes scaled integers for an exact
basis, residual and Boltzmann-sum check. Requires Python 3.10+, NumPy.
"""
from fractions import Fraction as Q
from math import comb, ceil, isqrt
import numpy as np

from quantum_ruler.thermal import log_up


def permutations(n):
    # rungs indexed by i, spin index 2i+j. Commuting half-turn,
    # rung-index reversal and row exchange.
    return [[2*(((-i if t & 2 else i)+(n//2 if t & 1 else 0)) % n)
             + (j ^ ((t >> 2) & 1))
             for i in range(n) for j in (0,1)] for t in range(8)]


def square_permutations():
    # On each coordinate independently translate by two and/or negate.
    return [[4*(((-i if u&2 else i)+(2 if u&1 else 0))%4)
             + (((-j if u&8 else j)+(2 if u&4 else 0))%4)
             for i in range(4) for j in range(4)] for u in range(16)]


def blocks(n, ratio, m, square=False):
    """Signed orbit coordinates, weights and 4*denominator times H."""
    if n not in (4,6,8) or not 0 <= m <= n:
        raise ValueError("invalid ring")
    j, r = ratio.denominator, ratio.numerator
    if not 0 < j <= 100 or not 0 < r <= 100:
        raise ValueError("small positive rational ratio required")
    bonds = [(i, (i+2)%(2*n), j) for i in range(2*n)]
    bonds.extend((i, i+1, r) for i in range(0, 2*n, 2))
    if square:
        if n!=8 or ratio!=1:
            raise ValueError("expected a uniform four by four torus")
        bonds = [(4*i+k,4*i+(k+1)%4,1) for i in range(4) for k in range(4)]
        bonds.extend((i,(i+4)%16,1) for i in range(16))
        perms = square_permutations()
    else:
        perms = permutations(n)
    yield from projected(n,m,bonds,perms)


def projected(n,m,bonds,perms):
    """Orbit coordinates for a checked group of commuting involutions."""
    active = set(x for x in range(1<<(2*n)) if x.bit_count() == m)
    orbits = []
    mask = (1<<(2*n))-1
    for x in sorted(active):
        if x not in active:
            continue
        images = [sum(((x>>i)&1)<<p for i,p in enumerate(perm)) for perm in perms]
        if m == n:
            images.extend([mask^z for z in images])
        active.difference_update(images)
        orbits.append(images)
    dim = 0
    for c in range(len(perms)*(2 if m==n else 1)):
        reps, weights, locations = [], [], {}
        for orbit in orbits:
            signed = {}
            for t,x in enumerate(orbit):
                s = (-1)**((c&t).bit_count())
                if x in signed and signed[x] != s:
                    break
                signed[x] = s
            else:
                for x, s in signed.items():
                    locations[x] = (len(reps), s)
                weights.append(len(signed))
                reps.append(orbit[0])
        if not reps:
            continue
        dim += len(reps)
        l = np.zeros((len(reps), len(reps)), dtype=np.int64)
        d = np.array(weights, dtype=np.int64)
        for i,x in enumerate(reps):
            for u,v,w in bonds:
                if ((x>>u)^(x>>v))&1:
                    l[i,i] -= w
                    dest = x^(1<<u)^(1<<v)
                    if dest in locations:
                        col, sign = locations[dest]
                        l[i, col] += sign*2*w
                else:
                    l[i,i] += w
        if not np.array_equal(l*d[:,None],l.T*d):
            raise ArithmeticError("nonsymmetric projected interaction")
        yield d, l
    if dim != comb(2*n,m):
        raise ArithmeticError("missing basis vectors")


def integer_spectrum(d, l, *, enclose=False):
    """Return rational lower bounds for each eigenvalue in units of L.

    d is the positive diagonal metric. Y is a matrix of signed amplitudes
    on representatives. Its lifted basis is diag(sqrt(d)) times Y.
    """
    sy, se = 1<<30, 1<<18
    m = len(d)
    if (not 0 < m <= 1800 or min(d) < 1 or max(d) > 32
            or int(abs(l).sum(axis=1).max()) > 10000):
        raise ValueError("outside integer safety limits")
    w = np.sqrt(d)
    h, q = np.linalg.eigh((w[:,None]*l)/w)
    if not (np.isfinite(h).all() and np.isfinite(q).all()
            and abs(h).max() < 12000 and abs(q).max() < 1.01):
        raise ArithmeticError("invalid candidate")
    y = np.rint(q/w[:,None]*sy).astype(np.int64)
    h = np.rint(h*se).astype(np.int64)
    # Certify s_min of the lifted Y is above 4/5. Use a coarser
    # independent rounded matrix for the Gram check. Cauchy-Schwarz
    # bounds all partial integer dot products by the max column norm^2.
    shift = 15
    scale = sy >> shift
    z = (y+(1<<(shift-1))) >> shift
    col_norm_sq = (z*z*d[:,None]).sum(axis=0)
    if max(col_norm_sq) >= 1<<31:
        raise ArithmeticError("basis length overflow")
    # Int32 products are exact under the norm check above.
    a = z.astype(np.int32)
    gram_scaled = np.einsum('ik,jk->ij', np.ascontiguousarray(a.T),
                            np.ascontiguousarray((a.T*d).astype(np.int32)),
                            optimize=False)
    err = gram_scaled.astype(np.int64)
    err[np.diag_indices(m)] -= scale**2
    g = int(abs(err).sum(axis=1).max())
    # s_min >= sqrt(1-g/S^2) - sqrt(sum(d)*m)/(2S).
    ds = int(sum(d))*m
    if 100*(scale**2-g) < 81*scale**2 or 25*ds > scale**2:
        raise ArithmeticError("candidate is not a certified basis")
    # sqrt(.81)-.1 = .8. Each residual entry fits signed 64 bits
    # since 1.01*(10000+12001)*2^48 < 2^63.
    res = -(y*h)
    for i,row in enumerate(l):
        for k in np.flatnonzero(row):
            res[i] += (int(row[k])*se)*y[k]
    # Round magnitudes upward before squaring. Use exact Python integers
    # for the sum over different rows.
    mag = (abs(res)+(1<<16)-1) >> 16
    if int(mag.max()) >= 1<<23:
        raise ArithmeticError("residual too large")
    sq = sum(int(a)*int(b) for a,b in zip((mag*mag).sum(axis=1),d))
    tol = Q((isqrt(sq)+1)*(1<<16)*5, 4*sy*se)
    low=[Q(int(x),se)-tol for x in h]
    if enclose:
        return low,[Q(int(x),se)+tol for x in h]
    return low


def exp_upper(x):
    """Bound exp(-x) using a power of the rational (1+x/k)^(-1)."""
    if x < 0:
        raise ValueError("shift must bound every eigenvalue below")
    if x == 0:
        return Q(1)
    # Upward fixed-point squaring, independent of platform libm.
    scale, k = 1<<60, 1<<21
    a = ceil(scale*k/(k+x))
    for _ in range(21):
        a = (a*a+scale-1)//scale
    return Q(a,scale)


def pressure(n, ratio, betas, verbose=False, square=False, ground=None):
    """Prove per-spin upper bounds on log Z for antiferromagnetic rings."""
    energies = []
    for m in range(n+1):
        band = []
        for d,l in blocks(n,ratio,m,square=square):
            band.extend(integer_spectrum(d,l))
        energies.extend(band*(1 if m==n else 2))
        if verbose:
            print(n, ratio, m, len(band), float(min(band)/(4*ratio.denominator)),flush=True)
    if len(energies) != 1<<(2*n):
        raise ArithmeticError("incomplete sector coverage")
    conv = 4*ratio.denominator
    # Round down all energies to one common grid to coalesce the sum.
    from collections import Counter
    hist = Counter(e*10**6//conv for e in energies)
    e0 = min(hist)
    if ground is not None and Q(e0,2*n*10**6) < ground:
        raise ArithmeticError('bulk lower bound not reached')
    values = []
    if verbose:
        print("bottom per site",e0/(2*n*10**6),flush=True)
    for beta in betas:
        if not isinstance(beta, Q) or beta <= 0:
            raise ValueError("betas must be positive fractions")
        z = sum(count*exp_upper(beta*Q(e-e0,10**6)) for e,count in hist.items())
        values.append((log_up(z)-beta*Q(e0,10**6))/(2*n))
    return values

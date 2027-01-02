"""Finite, independent matrix and quadrature checks. Requires NumPy."""
from itertools import product
from math import comb, cos, exp, sin, sqrt
import numpy as np

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

I = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.diag([1., -1.])
TEST = (0.5, 1/sqrt(3), 2/3, 10127/15000)


def kron(items):
    v = np.array(1.)
    for item in items:
        v = np.kron(v, item)
    return v


def dicke(m, r):
    return np.array([int(x.bit_count() == r) for x in range(1 << m)]) / sqrt(comb(m, r))


def projector(v):
    return np.outer(v, v.conj())


def noisy(v, a):
    """Sum the four physical Paulis on each pair of density-matrix indices."""
    m = len(v).bit_length()-1
    rho = projector(v).reshape([2]*(2*m))
    for j in range(m):
        t = np.moveaxis(rho, [j, m+j], [0, 1])
        t = sum(p * np.einsum('ij,jk...,lk->il...', u, t, u.conj())
                for u, p in zip([I, X, Y, Z], [(1+3*a)/4] + [(1-a)/4]*3))
        rho = np.moveaxis(t, [0, 1], [j, m+j])
    rho = rho.reshape(len(v), len(v))
    assert abs(np.trace(rho)-1) < 1e-12
    return rho


def exponential(u, m, a=1.):
    r = abs(u)
    if r == 0:
        return I
    return cos(r/sqrt(m))*I + 1j*a*sin(r/sqrt(m))/r * (u.real*X + u.imag*Y)


def characteristic(rho, m, args):
    op = kron(exponential(u, m) for u in args for _ in range(m))
    return np.einsum('ij,ji->', rho, op)


def separable(m, a, *, saturate=False):
    alpha, beta = (1+a)/2, (1-a)/2
    kappa = 1.0 if saturate else a*a/(2*alpha*beta)
    terms = []
    for signs in product((-1, 1), repeat=m):
        weight = (1-kappa+kappa*sum(signs)**2/m)/(2**m)
        assert weight > -1e-13
        # m+1 phases integrate all Fourier orders present in the projection.
        for j in range(m+1):
            phase = np.exp(2j*np.pi*j/(m+1))
            v = kron([sqrt(alpha), s*phase*sqrt(beta)] for s in signs)
            terms.append(v*sqrt(max(0., weight)/(m+1)))
    columns = np.column_stack(terms)
    return columns @ columns.conj().T


def clipped(m, a):
    """Build the positive part of the diagonal remainder in the refined bound."""
    alpha, beta = (1+a)/2, (1-a)/2
    kappa = min(1.0, a*a/(2*alpha*beta))
    saturated = separable(m, a, saturate=True)
    base = np.array([alpha, beta])
    flipped = base[::-1]
    diagonal = sum(kron(flipped if j == k else base for j in range(m))
                   for k in range(m)) / m
    remainder = diagonal - kappa*kron([base]*m)
    negative_mass = -np.minimum(remainder, 0.).sum()
    omega = kappa*saturated + np.diag(np.maximum(remainder, 0.))
    return omega/(1 + negative_mass), negative_mass


def single():
    err = 0.
    for m, a in product(range(2, 7), TEST):
        rho = noisy(dicke(m, 1), a)
        for u in (0.5+1.25j, 2-0.5j, 3.25+1.75j):
            c, s = cos(abs(u)/sqrt(m)), sin(abs(u)/sqrt(m))
            expected = c**m - (m-1)*a*a*s*s*c**(m-2)
            err = max(err, abs(characteristic(rho, m, [u])-expected))
        if a <= 1/sqrt(3):
            refined, negative_mass = clipped(m, a)
            assert abs(np.trace(refined)-1) < 1e-12
            assert np.abs(np.linalg.eigvalsh(rho-refined)).sum()/2 <= negative_mass + 1e-12
            omega = separable(m, a)
            delta = rho-omega
            d = np.linalg.eigvalsh(delta)
            assert np.abs(d).sum()/2 <= a/sqrt(m*(1-a*a)) + 1e-12
            err = max(err, np.max(np.abs(delta-np.diag(np.diag(delta)))),
                      abs(np.trace(omega)-1))
    assert err < 1e-12
    print(f"Noisy W law and product mixtures, m=2..6, max residual {err:.3g}")


TERMS = ((3, 0, 1/sqrt(2)), (2, 1, (1+1j)/sqrt(6)), (1, 2, 1j/sqrt(6)))


def compressed(m, a, args):
    """Count the intersection size between the bra and ket excitations."""
    def element(r, s, u):
        mat = exponential(u, m, a)
        total = 0j
        for k in range(max(0, r+s-m), min(r, s)+1):
            count = comb(r, k)*comb(m-r, s-k)
            total += (count*mat[0, 0]**(m-r-s+k)*mat[1, 1]**k
                      * mat[1, 0]**(r-k)*mat[0, 1]**(s-k))
        return total*sqrt(comb(m, r)/comb(m, s))
    return sum(c.conjugate()*d*element(r, t, args[0])*element(s, v, args[1])
               for r, s, c in TERMS for t, v, d in TERMS)


def gaussian_limit(a, args, order):
    """Four independent real Gaussian coordinates. Use the factored polynomial."""
    nodes, weights = np.polynomial.hermite.hermgauss(order)
    z = (nodes[:, None]+1j*nodes[None, :]).ravel()
    w = (np.outer(weights, weights)/np.pi).ravel()
    g1, g2 = z[:, None], z[None, :]
    polynomial = g1*(g1+g2)*(g1-1j*g2)/sqrt(12)  # conjugate of P(conj(G))
    phase = (np.conj(args[0])*g1+np.conj(args[1])*g2).real
    value = np.sum(w[:, None]*w[None, :]*abs(polynomial)**2*np.exp(2j*a*phase))
    prefactor = exp(-(1-2*a*a)*sum(abs(x)**2 for x in args)/2)
    return value*prefactor


def double():
    err = 0.
    directions = [(0.7+0.2j, -0.4+0.3j), (-0.25+1j, 0.55-1j)]
    for m, a in product((3, 4), TEST):
        v = sum(c*kron([dicke(m, r), dicke(m, s)]) for r, s, c in TERMS)
        rho = noisy(v, a)
        for args in directions:
            err = max(err, abs(characteristic(rho, m, args)-compressed(m, a, args)))
    assert err < 1e-12
    print(f"Two-register Pauli and counting calculations, m=3,4, max residual {err:.3g}")
    lengths = (100, 1000, 10000)
    max_errors = np.zeros(len(lengths))
    for a, args in product(TEST, directions):
        expected = gaussian_limit(a, args, 24)
        assert abs(expected-gaussian_limit(a, args, 20)) < 1e-11
        errors = [abs(expected-compressed(m, a, args)) for m in lengths]
        assert max(m*e for m, e in zip(lengths, errors)) < 4.
        assert errors[2] < errors[1] < errors[0]
        max_errors = np.maximum(max_errors, errors)
    print("Two-register limits against quadrature, max absolute discrepancy")
    for m, e in zip(lengths, max_errors):
        print(f"  m={m:5d}   {e:.6g}")


def interval():
    """Exercise the covariance argument and the radial comparison at a_0."""
    s, t = 1.e-9, 84
    z = (1-s)/3
    a = sqrt(z)
    directions = np.array([[1, 0], [1, 1], [1, 1j]], dtype=complex)
    directions /= np.linalg.norm(directions, axis=1, keepdims=True)
    # Real coordinates are ordered as (x1, y1, x2, y2).
    j = np.kron(I.real, np.array([[0., 1.], [-1., 0.]]))
    real = lambda v: np.column_stack((v.real, v.imag)).ravel()
    planes = [np.column_stack((real(v), real(1j*v))) for v in directions]
    rng = np.random.default_rng(84021)
    minimum = 1.
    for trial in range(500):
        u = np.linalg.qr(rng.normal(size=(2, 2)) + 1j*rng.normal(size=(2, 2)))[0]
        e = np.column_stack([real(v) for v in u.T])
        o = np.column_stack([e, j@e])
        lam = [np.ones(2), np.full(2, a), rng.uniform(a, 1, size=2)][trial % 3]
        values = np.concatenate([lam, z/lam])
        base = o @ np.diag(values) @ o.T
        root = o @ np.diag(np.sqrt(1-values)) @ o.T
        r = np.linalg.qr(rng.normal(size=(4, 4)))[0][:, :trial % 5]
        v = base + root @ r @ r.T @ root
        assert np.linalg.eigvalsh(v+1j*a*j).min() > -1e-12
        assert np.linalg.eigvalsh(v).max() <= 1+1e-12
        d, b = np.linalg.eigh(v)
        root_v = b @ np.diag(np.sqrt(d)) @ b.T
        k = root_v @ j @ root_v
        d, b = np.linalg.eigh(-k@k)
        w = a * root_v @ b @ np.diag(d**(-0.5)) @ b.T @ root_v
        assert np.linalg.norm(w@j@w-z*j) < 1e-12
        assert np.linalg.eigvalsh(v-w).min() > -1e-12
        covariances = [p.T @ v @ p - z*I.real for p in planes]
        least = [np.linalg.eigvalsh(c)[0] for c in covariances]
        assert sum(least) >= sqrt(3*z/8)-5*z/8-1e-12
        c = covariances[np.argmax(least)]
        minimum = min(minimum, max(least))
        mean = rng.uniform(-0.5, 0.5, 2)
        central = exp(-0.5*mean @ np.linalg.solve(c, mean))/sqrt(np.linalg.det(c))
        radial = exp(-0.5*mean @ np.linalg.solve(c+I.real/t, mean))
        radial /= sqrt(np.linalg.det(I.real+t*c))
        assert radial <= 21**0.2/t*central**0.8 + 1e-14
    assert minimum > 1/21

    # Integrate the polynomial against rescaled complex Gaussian nodes.
    # Reweighting the Gaussian avoids missing the narrow peak at zero.
    nodes, weights = np.polynomial.hermite.hermgauss(6)
    points = (nodes[:, None]+1j*nodes[None, :]).ravel()
    weights = (np.outer(weights, weights)/np.pi).ravel()
    pair = np.stack(np.meshgrid(points, points)).reshape(2, -1)
    masses = np.outer(weights, weights).ravel()
    def integral(g):
        return masses @ (np.abs(np.prod(directions.conj() @ g, axis=0))**2 / 3)
    assert abs(integral(pair)-1) < 1e-13
    scale = 1 + 2*t*z/(1+t*s)
    target = integral(pair/sqrt(scale))/(scale*(1+t*s))**2
    assert abs(target - (1+t*s)**3/(1+t*(s+2*z))**5) < 1.e-22
    central_sum = 0.
    for first in directions:
        second = np.array([-first[1].conj(), first[0].conj()])
        scale = 1+2*z/s
        g = np.column_stack((first/sqrt(scale), second)) @ pair
        central_sum += integral(g)/(s*scale)
    upper = 21**0.2/t*central_sum**0.8
    assert upper < 1.52e-9 < 1.66e-9 < target
    print(f"500 covariance tests, smallest best projection {minimum:.6g}")
    print(f"Radial comparison by quadrature, mixture <= {upper:.8g}, target {target:.8g}")


if __name__ == "__main__":
    single()
    double()
    interval()

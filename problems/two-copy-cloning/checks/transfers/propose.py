"""Numerical proposals only. The command always replays both witnesses exactly."""

from fractions import Fraction
import numpy as np

from exact import bounds, digest


def floating(x):
    a, b, d = bounds(x, 256)
    return (a+b)/(2*d)


def symmetric(a):
    return (a+a.T)*0.5


def root(a):
    values, basis = np.linalg.eigh(symmetric(a))
    return (basis*np.sqrt(np.maximum(0.0, values))) @ basis.T


def solve(blocks, steps):
    """Maximize the smoothed trace of a square root over density matrices."""
    n = len(blocks[0])
    identity = np.eye(n)
    rho = identity/n
    ht = blocks.transpose(0, 2, 1)
    hi = np.inf
    lo = -np.inf
    price = rows = None

    for delta in (1e-4, 1e-7, 1e-10, 1e-13, 1e-15):
        def image(q):
            return symmetric((blocks @ q @ ht).sum(axis=0))+delta*identity

        def obj(q):
            return np.sum(np.sqrt(np.maximum(0.0, np.linalg.eigvalsh(image(q)))))

        for _ in range(steps):
            eigenvalues, p = np.linalg.eigh(image(rho))
            r = np.sqrt(np.maximum(delta*0.5, eigenvalues))
            inv = (p/r) @ p.T
            k = symmetric((ht @ inv @ blocks).sum(axis=0))
            spectrum, v = np.linalg.eigh(k)
            top = spectrum[-1]
            center = np.sum(k*rho)
            upper = np.sum(r)*top
            if upper < hi:
                price = symmetric((p*r) @ p.T)*top
                hi = upper
            if center**2 > lo:
                rows = root(rho) @ ht @ inv
                lo = center**2
            gap = top-center
            if gap <= n*delta**0.5 or hi-lo <= 1e-11:
                break
            # Try a unit step and halve until Armijo's condition holds.
            # A normalized K rho K update can accelerate nearly singular cases.
            vertex = np.outer(v[:, -1], v[:, -1])
            step = 1.
            current = np.sum(r)
            while step > 2.0**-45:
                trial = (1.-step)*rho+step*vertex
                val = obj(trial)
                if val >= current+step*gap/4:
                    break
                step *= .5
            other = symmetric(k @ rho @ k)
            if np.trace(other) > 0:
                other /= np.trace(other)
                if obj(other) > max(current, val):
                    rho = other
                    continue
            if step <= 2.0**-45:
                break
            rho = trial
    if not (np.isfinite(price).all() and np.isfinite(rows).all()):
        raise ArithmeticError("nonfinite proposal")
    return rows, price


def propose(data, tab, steps):
    blocks = np.array([[[floating(x) for x in row] for row in a] for a in tab.H])
    scale = float(np.linalg.norm(blocks))
    if not 0 < scale < np.inf:
        raise ArithmeticError("rescale the matrix input before numerical search")
    blocks /= scale
    n = tab.n
    rows, price = solve(blocks, steps)
    # Add a margin before rounding the two certificates. The verifier still
    # performs the full positive semidefinite tests after rounding.
    scale_rows = max(1., float(np.linalg.norm(rows.reshape(-1, n), 2)))
    rows *= (1.-5e-11)/scale_rows
    flat = blocks.reshape(-1, n)
    bottom = np.linalg.eigvalsh(np.kron(np.eye(4), price)-flat@flat.T)[0]
    price += (max(-bottom, 0.)+5e-11)*np.eye(n)

    def rational(a, factor=Fraction(1)):
        den = 10**14
        return [[str(Fraction(round(float(x)*den), den)*factor) for x in r] for r in a]

    return {"input": digest(data), "rows": [rational(a) for a in rows],
            "price": rational(price, Fraction(str(scale))**2)}

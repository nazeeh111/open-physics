"""Independent finite controls for the local relative-entropy proof."""
from fractions import Fraction as Q
from math import ceil, cos, exp, fsum, hypot, isclose, log, sin


def mean_cube():
    """Compute tensor moments by explicit convolution, with exact rational masses."""
    cases = 0
    for den in [2, 4, 8, 16]:
        for a in [1, 2, 3]:
            for b in [2, 3, 7]:
                for scale in [Q(1, 8), Q(1), Q(4)]:
                    weights = [(Q(0), 1 - Q(1, den)),
                               (a*scale, Q(1, 3*den)),
                               (b*scale, Q(2, 3*den))]
                    x, y, z = [sum(q * u**k for u, q in weights)
                               for k in (1, 2, 3)]
                    n = ceil(1/x)
                    dist = {Q(0): Q(1)}
                    for _ in range(n):
                        out = {}
                        for u, p in dist.items():
                            for v, q in weights:
                                out[u+v] = out.get(u+v, Q(0)) + p*q
                        dist = out
                    rough = (1 + sum(p*u**3 for u, p in dist.items()))/n
                    assert rough == 1/Q(n)+z+3*(n-1)*x*y+(n-1)*(n-2)*x**3
                    assert rough <= Q(7, 2)*(x+z)
                    cases += 1
    return cases


def hinge(a, b, t):
    """Tr[(a-t*b)_+] for two real symmetric density matrices."""
    x, z = a[0]-t*b[0], a[1]-t*b[1]
    # Matrices are (1/2) * (I + x*sigma_x + z*sigma_z).
    return max(0.0, (1-t+hypot(x, z))/2)


def entropy(p, q, th):
    # rho has eigenvalues p, 1-p. Sigma has q, 1-q in a rotated basis.
    a, b = (0, 2*p-1), ((2*q-1)*sin(2*th), (2*q-1)*cos(2*th))
    w = cos(th)**2
    exact = (p*log(p) + (1-p)*log(1-p)
             - (p*w+(1-p)*(1-w))*log(q)
             - ((1-p)*w+p*(1-w))*log(1-q))
    # For t >= 1/min(p,q,1-p,1-q) both positive parts vanish.
    du = -log(min(p, q, 1-p, 1-q))/50000
    times = [exp((k+0.5)*du) for k in range(50000)]
    first = du*fsum(hinge(a, b, t) for t in times)
    reverse = du*fsum(hinge(b, a, t)/t for t in times)
    assert isclose(exact, first+reverse, abs_tol=5e-9)
    # Deliberately corrupt the reverse weight.
    assert abs(exact-first-du*fsum(hinge(b, a, t) for t in times)) > 1e-6


if __name__ == "__main__":
    print("Tensor convolution checked", mean_cube())
    for p in [0.04, 0.2, 0.85]:
        for q in [0.01, 0.3, 0.6]:
            for th in [0.3, 0.9]:
                entropy(p, q, th)
    print("Noncommuting entropy integrals and negative controls checked", 18)

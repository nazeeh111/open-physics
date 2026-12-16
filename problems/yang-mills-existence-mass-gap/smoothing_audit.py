#!/usr/bin/env python3
"""Independent finite controls for the conditional-copy and Gaussian-cut estimates."""
from math import cos, sin, pi, exp, sqrt, fsum
from itertools import product


def adjacent(n, beta, active):
    # Two rows, temporal links fixed to identity. Each horizontal pair occurs
    # in both adjacent plaquettes. Quadrature on Z/nZ estimates Haar integrals.
    c = [cos(2*pi*j/n) for j in range(n)]
    s = [sin(2*pi*j/n) for j in range(n)]
    delta = [exp(2*beta*(v-1)) for v in c]
    normal = fsum(delta)
    delta = [p/normal for p in delta]
    a = fsum(p*v for p,v in zip(delta,c))
    law = [1.] + [0.]*(n-1)
    eps = 0.375
    tests = 0
    maxerr = 0.
    for m in range(1, max(active)+1):
        old = law
        law = [fsum(delta[i]*old[(j-i)%n] for i in range(n)) for j in range(n)]
        if m not in active:
            continue
        assert abs(fsum(law)-1.) < 1.e-11
        cross = fsum(law[j]*c[y]*c[(y+j)%n]/n for y in range(n) for j in range(n))
        assert abs(cross - 0.5*a**m) < 1.e-11
        if m == 2:
            assert cross > .2   # control for false unconditional independence
        for B in [-1.,1.]:
            p = [[0.5+eps*B*(c[(y+j)%n]-c[y])/4 for j in range(n)] for y in range(n)]
            mean = fsum(law[j]*(p[y][j]*c[(y+j)%n]+(1-p[y][j])*c[y])/n
                        for y in range(n) for j in range(n))
            target = eps*B*(1-a**m)/4
            maxerr = max(maxerr, abs(mean-target))
            assert abs(mean-target) < 1.e-11
            J = 2*fsum(law[j]*s[(y+j)%n]**2/(64*n*p[y][j]) for y in range(n) for j in range(n))
            assert 1/48-1.e-11 <= J <= 1/16+1.e-11
            # Choose one link of the first contour. The other contour's total
            # y is Haar and is independent of the remaining difference k.
            # Multiply by 2 by symmetry and divide by eps^2*m.
            I = 0.
            for y in range(n):
                root = [sqrt(z) for z in p[y]]
                for k in range(n):
                    mu = fsum(delta[i]*root[(k+i)%n] for i in range(n))
                    v = fsum(delta[i]*(root[(k+i)%n]-mu)**2 for i in range(n))
                    I += old[k]*v/n
            I *= 2/eps**2
            assert (1-a*a)/48-1.e-11 <= I <= (1-a*a)/16+1.e-11
            tests += 1
    return tests, maxerr


def gaussian():
    # Two scalar input points, no gauge projection, asymmetric positive M.
    # F(z) = z + t * (z^3 - (1+3/beta) z) smooths to f(x)=x at x=+-1.
    cycles = steps = failures = 0
    for beta in [1., 2., 5.]:
        t = -2/(4+18/beta+6/beta**2)
        h = (1+2*t)**2/beta + 18*t*t/beta**2 + 6*t*t/beta**3
        def prod(x,y):
            return (1+2*t)**2/beta + 18*t*t*x*y/beta**2 + 6*t*t/beta**3 - (x-y)**2
        # Anti-aligned complement with off-diagonal ones has a negative
        # eigenvalue. It forces the putative one-step conclusion to fail.
        assert prod(-1,1) < 0 and 4 > h
        failures += 1
        for N in [2,3,4,5,8,9]:
            samples = []
            for x in product([-1,1], repeat=N):
                w = 1.
                for i in range(N):
                    w *= (2.5+0.5*x[i])**2 * exp(beta*(x[i-1]*x[i]-1))
                samples.append((w,x))
            norm = fsum(w for w,_ in samples)
            D = [fsum(w*(x[0]-x[j%N])**2 for w,x in samples)/norm for j in range(N+1)]
            pair = fsum(w*prod(x[0],x[1]) for w,x in samples)/norm
            assert 0 <= pair <= h-D[1]+1.e-12
            for j in range(1,N):
                assert 2*D[j] >= D[j-1]+D[j+1]-1.e-12
                assert D[j] <= min(j,N-j)*h+1.e-12
                steps += 1
            cycles += 1
    return cycles, steps, failures


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    cases = [adjacent(n,beta,[2,8,32,64]) for n in [32,64] for beta in [1.,4.]]
    print("Adjacent loop cases and worst conditional-copy residual", sum(x for x,_ in cases), max(y for _,y in cases))
    print("Gaussian cycles, lags and failed anti-alignment controls", gaussian())

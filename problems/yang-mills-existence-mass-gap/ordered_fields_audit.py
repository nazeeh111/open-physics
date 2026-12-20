#!/usr/bin/env python3
"""Independent controls for ordered-fields.tex. Run with Python 3.10 or newer.

Uses complex phases in the ordered vector, exact polynomial test jets, an
atomless family of shell measures, and the minimum from paired moments.
The shell family tests implications for measures. It supplies no local theory.
"""
from cmath import exp
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb, factorial, pi


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


def ordered_vectors():
    # Three non-vacuum energies, including an energy degeneracy with two
    # different momenta. The letter and test adjoints are independent.
    energy = (0, 1, 1, 3)
    momentum = (0, -1, 1, 2)
    I = range(len(energy))
    letters = (
        ((0, 1, 2j, 2), (3j, 1, -1, 1j), (2, 1, 0, -2j), (1, 0, 1, 2)),
        ((1, 2, 1, -1), (1, 1j, 0, 1), (0, 1j, 1, 2), (1j, 2, 0, 0)),
        ((2, 1j, 0, 2), (1, -1, 2, 0), (1j, 1, 3, 2), (1, 0, 1j, -1)),
    )
    # Each test is a finite linear combination of point translations (t,x).
    tests = (
        ((1+1j, .3, -.7), (-.5, -.1, .4)),
        ((2, -.4, .3), (-1j, .8, -.3)),
        ((.5j, .9, .5), (1, -.2, -.6)),
    )

    def smear(A, f, m, n):
        return A[m][n]*sum(w*exp(1j*(t*(energy[m]-energy[n])
                                      - x*(momentum[m]-momentum[n]))) for w,t,x in f)

    for A, f in zip(letters, tests):
        star = tuple(tuple(A[n][m].conjugate() for n in I) for m in I)
        bar = tuple((w.conjugate(), t, x) for w,t,x in f)
        for m,n in product(I, repeat=2):
            check(abs(smear(star,bar,n,m)-smear(A,f,m,n).conjugate()) < 1e-12,
                  ("joint adjoint",m,n))

    def collapsed(h):
        v = [1,0,0,0]
        for A, f in reversed(tuple(zip(letters,tests))):
            v = [exp(-h*energy[m])*sum(smear(A,f,m,n)*v[n] for n in I) for m in I]
        return v

    def source(h, mutation):
        r = min(h,1)/8
        result = [0j]*len(energy)
        for samples in product(*tests):
            for path in product(I, repeat=3):
                amplitude = 1
                last_z = last_x = 0
                for j,(w,t,x) in enumerate(samples):
                    m,n = path[j], (path+(0,))[j+1]
                    z = (-t if mutation=="time" else t) + 1j*(j+1)*h
                    X = -x if mutation=="space" else x
                    pad = (2 if mutation=="first" else 1) if j==0 else (
                        1 if mutation=="later" else 2)
                    interval = -1j*(z-last_z)-pad*r
                    bar = letters[j][m][n]*exp(-r*(energy[m]+energy[n]))
                    amplitude *= w*exp(-energy[m]*interval-1j*momentum[m]*(X-last_x))*bar
                    last_z,last_x = z,X
                result[path[0]] += amplitude
        return result

    for h in (.09,.81,1.,1.24):
        target = collapsed(h)
        for mutation in (None,"first","later","space","time"):
            error = max(abs(a-b) for a,b in zip(target, source(h,mutation)))
            check(error < 2e-12 if mutation is None else error > 1e-4, (h,mutation,error))
    print("Complex ordered vectors agree at four widths. All 16 changed signs or pads disagree.")


def charge_jets():
    # Test the signs where the cutoff is one. The omitted derivatives of
    # the cutoff have spacelike support in the actual charge argument.
    for i,j,k in permutations(range(3)):
        x = (Q(1,3),Q(-1,4),Q(2,5))
        unit = lambda a,b: int(a==b)
        y = 1-sum(t*t for t in x)
        # rho=(1-|x|^2)^4. The computation uses its derivatives at this
        # interior point, so multiplying by an outer radial cutoff is harmless.
        grad = [-8*t*y**3 for t in x]
        hess = [[48*x[a]*x[b]*y**2 - 8*unit(a,b)*y**3
                 for b in range(3)] for a in range(3)]
        Lgrad = [x[i]*hess[j][a]-x[j]*hess[i][a] for a in range(3)]
        check(-Lgrad[i]==grad[j] and Lgrad[k]==0, "orbital sign")
        for a in range(3):
            # D_ik(rho) has coefficients -grad_i on J_k, +grad_k on J_i.
            spin = grad[k]*unit(a,j)
            orbital = Lgrad[i]*unit(a,k)-Lgrad[k]*unit(a,i)
            desired = -grad[j]*unit(a,k)+grad[k]*unit(a,j)
            check(spin+orbital==desired, "rotation of the curl")
            if a in (j,k):
                check((spin-orbital if a==k else orbital-spin)!=desired, "wrong sign")
            charge = lambda g: g[i]*unit(a,j)-g[j]*unit(a,i)
            check(charge([unit(i,b) for b in range(3)])==unit(a,j), "-D(x_i)")
            check(charge([2*t for t in x])/2==x[i]*unit(a,j)-x[j]*unit(a,i),
                  "-D(|x|^2)/2")
    print("All six axis orders give the tensor and orbital signs and both charge substitutions.")


def shell_control():
    # X=[0,1], pi Lebesgue, rho_2=s^2 1_{s>chi^2} ds, rho_0=beta=0.
    # With z=sqrt(1-(chi/E)^2), the integrals in 12 pi^2 sigma'/E^7
    # and 4 pi^2 nu'/E^9 become polynomials on [0,1].
    def J(z):
        return Q(2,3)*z**5-Q(2,7)*z**7

    def D(z):
        return Q(2,7)*z**7-Q(2,9)*z**9

    check(J(1)==Q(8,21) and D(1)==Q(4,63), "gapless shell")
    for n in range(129):
        z=Q(n,128)
        y=1-z*z
        check(Q(10,3)*z**4-2*z**6==2*z**4*(y+Q(2,3)), "mixed primitive")
        check(2*z**6-2*z**8==2*z**6*y, "curl primitive")
        check(0<=D(z)<=J(z)<=J(1), "cone estimate")
        if z*z>=Q(3,4):
            check(D(z)>=D(Q(3,4))>0,"uniform single scale")
    # For all n>=6 and chi<a, E in [2a,3a] gives z>=sqrt(3)/2.
    # Pull the lower bound through a^-10 times this shell integral.
    for n in (6,7,13):
        floor = D(Q(3,4))*Q(3**10-2**10,10*4**(2*n))
        check(floor>0,"common floor in units of 1/(4 pi^2)")
    # At chi=0, g(u)=u^8 G(u) is constant h. Averaging over chi in [0,1]
    # costs at most E extra because sigma' vanishes for chi>=E.
    h = J(1)*factorial(7)/2**8  # units of 1/(12 pi^2)
    for K in (0,4,12,32):
        avg = sum(Q(1,4**(K-j))*4*h/2**j for j in range(K+1))
        check(avg < 8*h/2**K and h>0, "mean versus supported endpoint")
    print("Atomless shell family has a common curl floor and vanishing dyadic mean.")
    print(f"The zero-mass endpoint retains g = {float(h)/(12*pi**2):.10g}.")


def moment_control():
    # Uniform Y on [2,3], moments obtained by integration. Test p=(3-Y)^s.
    # Degree s needs moments up to 2s+1 or 4s+2 raw signs.
    moment = lambda j: Q(3**(j+1)-2**(j+1),j+1)
    for s in range(14):
        c=[(-1)**j*comb(s,j)*3**(s-j) for j in range(s+1)]
        def form(shift):
            return sum(a*b*moment(i+j+shift)
                       for i,a in enumerate(c) for j,b in enumerate(c))
        check(form(0)==Q(1,2*s+1) and form(1)/form(0)==2+Q(1,2*s+2),
              ("atomless variational quotient",s))
    # Ignoring a separation heat, replacing the phase by a fresh draw,
    # or putting the moment limit before removing a regulator changes the law.
    for u,v in product((1,2,4),repeat=2):
        for shift in (9,11,15):
            centers=(2*shift-u,2*shift+u,4*shift-v,4*shift+v)
            gaps=tuple(b-a for a,b in zip(centers, centers[1:]))
            extra=2*shift-2*u-2*v
            check(gaps==(2*u,u+extra+v,2*v) and extra>0,"slab geometry")
    check(moment(2)>moment(1)**2,"whole-word averaging")
    # For fixed r, m_N(r)=1-2^-N+2^(2r-N) approaches 1. For fixed N,
    # its 2r-th root tends to 2. Explicit points on both sides follow.
    at = lambda n,r: 1+Q(4**r-1,2**n)
    check(at(100,10)<Q(1001,1000)**20 and at(10,100)>Q(19,10)**200,
          "order of limits")
    print("Atomless minimum, nine pair geometries at three gaps, and limit order passed.")


if __name__ == "__main__":
    ordered_vectors()
    charge_jets()
    shell_control()
    moment_control()

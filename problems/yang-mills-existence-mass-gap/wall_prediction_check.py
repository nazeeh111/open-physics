#!/usr/bin/env python3
"""Independent finite checks for wall-prediction.tex. Python standard library.

The finite gauge, Gaussian and matrix models test specific identities.
They provide no estimate uniform in physical time for Yang--Mills theory.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import acosh, cos, factorial, isclose, prod, sin, sinh, sqrt, tanh
from random import Random


def ties():
    """A tied spatial coordinate with strictly positive temporal clearance."""
    for m in (4, 16, 64, 256):
        a = Q(1, m)
        for p in (5, 7, 9):
            # For the sampled points no periodic wrapping occurs.
            def f(y):
                return 1 + 3*y + (2 + Q(1, p))*y**2
            def bad(y):
                return f(y) + int(y == 0)
            assert (f(a) - f(-a)) / (2*a) == 3
            assert (f(a) - 2*f(0) + f(-a))/a**2 == 4 + Q(2, p)
            assert (bad(a)-bad(0))/a == (f(a)-f(0))/a - m
            # The spike is invisible at every generic placement.
            assert f(a) == bad(a) and f(0) != bad(0)
    return 12


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def tensor():
    count = 0
    for p in product(range(-2, 3), repeat=3):
        a = dot(p,p)
        w = (0, -p[2], p[1])
        b = dot(w,w)
        # Twice the polarization, to keep the calculation integral.
        R = [[2*a*w[i]*w[j] - b*(a*(i==j)-p[i]*p[j])
              for j in range(3)] for i in range(3)]
        assert sum(R[i][i] for i in range(3)) == 0
        assert all(dot(x,p)==0 for x in R)
        assert sum(dot(x,x) for x in R) == 2*a*a*b*b
        # Transversality must make every spatial rank-one boost correction vanish.
        for k in (-2,1,5):
            B = [[int(i==j)+k*p[i]*p[j] for j in range(3)] for i in range(3)]
            for i,j in product(range(3), repeat=2):
                assert sum(B[i][u]*R[u][v]*B[v][j]
                           for u,v in product(range(3),repeat=2)) == R[i][j]
            count += 1
    return count


def rates():
    """AR(1) Gaussian Markov chain with a mark extending into its past.

    The line covariance is lam**distance. The mark is sum(r**l * Y[-l]).
    Under reflection the mark sees future sites with geometric weights.
    Markov conditioning on the entire future gives a boundary term plus
    the untouched tail. The cap vector is 1/(1-r/lam) in the one-particle sector.
    """
    cases = 0
    for lam,r,h in product((Q(3,4),Q(4,5)), (Q(1,5),Q(1,8)), (1,2)):
        v = 1/(1-r/lam)
        tail_var = (1+r*lam)/((1-r**2)*(1-r*lam))
        for n in (4,8,16,32):
            t = 2*n+h
            # Covariance of the independent innovation after the first future site.
            past = sum(r**k*lam**(t-k) for k in range(t))
            D2 = past**2 + 2*past*r**t/(1-r*lam) + r**(2*t)*tail_var
            boundary = past + r**t/(1-r*lam)
            assert D2 >= boundary**2
            assert abs(D2-(lam**t*v)**2) <= 8*r**t
            W = sum(r**k*lam**(2*n-k) for k in range(n+1))
            W += r**(n+1)*lam**(n+1)/(1-r*lam)
            assert abs(W-lam**(2*n)*v) <= 2*r**(n+1)
            # Equal compensation turns the physical exponential into a constant.
            assert abs(W/lam**(2*n)-v) <= 2*(r/lam)**(n+1)
            cases += 1
    return cases


def laplace():
    """Finite tests of power summation and the TT density constant.

    For one fixed momentum the change u=E-|p| makes s=2pu+u^2.
    Unit density coefficient and padding d give an exact polynomial integral.
    """
    count = 0
    for a,p,d in product((Q(1,3),Q(1,8)),(Q(1,2),Q(3,2)),(Q(1,3),Q(2))):
        target = p*p/(8*a**3)
        errors = []
        for n in (10**3, 10**4, 10**5):
            k = 4*a*n+2*d
            exact = sum(c*factorial(l)/k**(l+1)
                        for l,c in [(2,4*p*p),(3,4*p),(4,Q(1))])
            errors.append(abs(n**3*exact/target-1))
            count += 1
        assert errors[1] < errors[0]/5 and errors[2] < errors[1]/5
    for k in range(2,21):
        x = Q(k-1,k)
        sums = (1/(1-x)-1, x/(1-x)**2, x*(1+x)/(1-x)**3)
        for q,y in enumerate(sums):
            assert Q(1,2) <= y/k**(1+q) <= 2
            count += 1
    return count


def finite_wilson():
    """Two-dimensional periodic Z/2 Wilson cylinder with two spatial links.

    The two temporal links are summed explicitly on every transfer step.
    A plaquette with value +1 has weight 4, a plaquette with value -1
    has weight 1. The kernel depends only on each row holonomy.
    """
    row = list(product((-1,1),repeat=2))
    T = {}
    for a,b in product(row,repeat=2):
        key = (prod(a),prod(b))
        y = sum(prod(4 if a[i]*t[1-i]*b[i]*t[i] == 1 else 1 for i in range(2))
                for t in row)
        assert T.setdefault(key,y)==y
    tmax = 16
    # Keep the selector separate from the source and from both swept strips.
    g = {-1:1,1:3}
    records = []
    omega = [defaultdict(int) for _ in range(3)]
    marked = [defaultdict(int) for _ in range(3)]
    reflected = 0
    for u in product((-1,1),repeat=tmax):
        w = g[u[5]]*g[u[-5]]*prod(T[u[j-1],u[j]] for j in range(tmax))
        x = u[3]
        cuts = tuple((u[j],u[tmax//2-j]) for j in range(3))
        reflected += w*x*u[-3]
        records.append((w,cuts))
        for s,ws in enumerate(cuts):
            omega[s][ws] += w
            marked[s][ws] += w*x
    b = [{ws:Q(marked[s][ws],mass) for ws,mass in omega[s].items()}
         for s in range(3)]
    norms = [sum(mass*b[s][ws]**2 for ws,mass in omega[s].items())
             for s in range(3)]
    assert norms[0] == reflected
    assert 0 < norms[0] < norms[1] < norms[2]
    joint = defaultdict(int)
    for w,cuts in records:
        joint[cuts] += w
    for s,t in ((0,1),(0,2),(1,2)):
        for ws in omega[s]:
            assert sum(w*b[t][cuts[t]] for cuts,w in joint.items() if cuts[s]==ws) == marked[s][ws]
        loss = sum(w*(b[t][cuts[t]]-b[s][cuts[s]])**2 for cuts,w in joint.items())
        assert norms[t]-norms[s] == loss
    return len(records)


def mult(a,b):
    # Unit quaternions with the normalized SU(2) real trace in coordinate zero.
    w,x,y,z = a
    r,s,t,u = b
    return (w*r-x*s-y*t-z*u, w*s+x*r+y*u-z*t,
            w*t-x*u+y*r+z*s, w*u+x*t-y*s+z*r)


def inv(a):
    return (a[0],-a[1],-a[2],-a[3])


def unit(rng):
    x = [rng.gauss(0,1) for _ in range(4)]
    return tuple(v/sqrt(dot(x,x)) for v in x)


def transport():
    rng = Random(7519)
    bad = 0
    for _ in range(128):
        a,b,t,u = [unit(rng) for _ in range(4)]
        k = rng.uniform(-2,2)
        l = rng.uniform(-2,2)
        def flow(z): return (cos(z),sin(z),0,0)
        def shifted(z,correct=True):
            r = u if correct else inv(u)
            y = mult(mult(inv(r),flow(l*z)),r)
            return mult(mult(mult(mult(flow(k*z),a),t),inv(mult(y,b))),inv(u))[0]
        corner = mult(mult(mult(a,t),inv(b)),inv(u))
        rhs = mult(flow(k-l),corner)[0]
        assert abs(shifted(1)-rhs)<1e-12
        bad += abs(shifted(1,False)-rhs)>1e-9
        eps = 1e-4
        hess = (2*shifted(0)-shifted(eps)-shifted(-eps))/eps**2
        assert abs(hess-(k-l)**2*corner[0])<2e-6
        assert hess <= (k-l)**2+2e-6
    assert bad==128
    return bad


def profiles():
    count = 0
    for L,K,m in product((1,2,4,8),(1,3,5,7),(0.,0.2,1.,4.)):
        z = acosh(1+m*m/2)
        def branch(t,j):
            if z==0: return 1-j/t
            return sinh((t-j)*z)/sinh(t*z)
        c = [branch(L,-j) if j<0 else branch(K,j) for j in range(-L,K+1)]
        cost = sum((x-y)**2 for x,y in zip(c,c[1:])) + m*m*dot(c,c)
        exact = (sinh(z)*(1/tanh(L*z)+1/tanh(K*z)) if z else 1/L+1/K)
        assert isclose(cost,exact,rel_tol=1e-11)
        # Gaussian precision on sites 1..K, endpoint K free. Solve two
        # systems via Schur elimination to check the centered score equality.
        def solve(which):
            rhs = [int(i==which) for i in range(K)]
            d = [2+m*m]*(K-1)+[1.]
            for i in range(1,K):
                rhs[i]+=rhs[i-1]/d[i-1]
                d[i]-=1/d[i-1]
            x=[0.]*(K+1)
            for i in reversed(range(K)):
                x[i]=(x[i+1]+rhs[i])/d[i]
            return x[K-1]
        assert isclose(solve(0),c[L+K-1]*solve(K-1),rel_tol=1e-10)
        count+=1
    return count


if __name__ == "__main__":
    for check in (ties, tensor, rates, laplace, finite_wilson, transport, profiles):
        print(f"{check.__name__}: {check()} passed")


#!/usr/bin/env python3
"""Exact tests for paper/orbits.tex. Use python3 -B checks/orbits.py.

The finite checks use the spin-zero projector in the balanced word basis,
the lattice of rearranged singlets and an independent basis of alternating
tensors in the environment.
"""

from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb


def require(ok, label):
    if not ok:
        raise ValueError(label)


def series(x):
    z = (x-1)/(x+1)
    require(0 <= z <= F(1, 3), "logarithm reduction")
    lo = 2*sum(z**i/i for i in range(1, 33, 2))
    return lo, lo + 2*z**33/(33*(1-z*z))


def logarithm(x):
    require(x > 0, "positive logarithm argument")
    if x < 1:
        lower, upper = logarithm(1/x)
        return -upper, -lower
    k = 0
    while x >= 2:
        x /= 2
        k += 1
    return tuple(v+k*u for v,u in zip(series(x), series(F(2))))


def divergence(t, u):
    p = (1+t)/2
    return tuple(p*a+(1-p)*b for a,b in zip(
        logarithm(p/(p-t*u)), logarithm((1-p)/(1-p+t*u))))


def binary_bound():
    T, m, d = F(17,25), F(117,200), F(4,25)
    require((1-T)/2 == d and 1-(2*T/(1+T))**2 > m*m, "measurement")

    def derivative_sign(u):
        y = 1-2*u
        return (1-T*T)*(1-m*m*y*y) - (1-d)*(1-m*m)*(1-T*T*y*y)

    left, right = F(728,1000), F(729,1000)
    require(derivative_sign(F(1,2)) < derivative_sign(left) < 0
            < derivative_sign(right) < derivative_sign(F(1)), "larger root")
    lower = d*logarithm(1/(1-left))[0] + (1-d)*divergence(m,left)[0]
    upper = divergence(T,right)[1]
    require(lower-upper > F(3,1000), "strict divergence comparison")
    print("One-bit comparison passed. Certified margin at the local minimum > 0.003 nats.")


def extra_observation():
    # Verify the algebra giving the second derivative of f_b after the
    # positive common power of f_b has been removed. A and B stand for the
    # two weighted beta powers before taking the 1/beta power.
    for u in (F(0), F(1,7), F(-3,11), F(2,3)):
        x, y = 1+u, 1-u
        for a, b in ((0,1), (1,0), (3,1), (3,7), (19,5)):
            numer = (a/x**2+b/y**2)*(a+b) - (a/x-b/y)**2
            require(numer == 4*a*b/(1-u*u)**2, "second derivative")


def shell_overlap():
    # For rational A and B=1-A, avoid irrational coordinates by
    # checking the determinant and the two diagonal entries
    # of C*C+L*L in factored form. The off-diagonal is a polynomial of
    # degree one in the phase after division by sqrt(B/2)*sin(theta).
    for A in (F(8,9), F(1,9), F(9,10), F(3,4)):
        B = 1-A
        for c in (F(1), F(3,5), F(12,13), F(-4,5), F(-1)):
            s2 = 1-c*c
            # det L after dividing by sqrt(AB)*omega/2
            require(-c*(c-1)-s2 == c-1, "rotation determinant")
            for phase_cos in (F(1), F(-1), F(3,5), F(-5,13)):
                first = (A*A + (B*c)**2 + 2*A*B*c*phase_cos + B*s2/2
                         + A*B*(1+c*c-2*c*phase_cos) + B*s2/2)
                second = B*s2/2 + (1+c)**2/4 + A*s2/2 + (c-1)**2/4
                require(first == second == 1, "orthonormal columns")
            require(-B*c+(1+c)/2-A*c+(c-1)/2 == 0, "column inner product")


def multiply(a, b):
    return [[sum(x*y for x,y in zip(row,col) if x and y)
             for col in zip(*b)] for row in a]


def trace(a):
    return sum(row[i] for i,row in enumerate(a))


def solve(a, b):
    n = len(a)
    rows = [list(map(F, r+s)) for r,s in zip(a,b)]
    for j in range(n):
        require(rows[j][j] > 0, "independent highest weight basis")
        rows[j] = [x/rows[j][j] for x in rows[j]]
        for i in range(n):
            if i != j and (v := rows[i][j]):
                rows[i] = [x-v*y for x,y in zip(rows[i],rows[j])]
    return [r[n:] for r in rows]


def lattice(a):
    # Build the Gram matrix without Clebsch-Gordan coefficients. Check
    # the Dyck subdeterminant and integrality for every balanced word.
    words = list(map(frozenset, combinations(range(2*a), a)))
    dyck, down = [], [0]*(a+1)
    for ones in words:
        height, steps = 0, []
        for index in range(2*a):
            if index in ones:
                if height == 0:
                    break
                steps.append(height)
                height -= 1
            else:
                height += 1
        else:
            dyck.append(ones)
            for h in steps:
                down[h] += 1
    d = len(dyck)
    require(d*(a+1) == comb(2*a, a), "Dyck count")
    expected = F(a+1)**d
    for h in range(1, a+1):
        count = comb(2*a, a-h) - (comb(2*a,a-h-1) if h < a else 0)
        require(down[h] == count, "marked downward steps")
        expected *= F(h, h+1)**count

    def gram(targets):
        return [[F((-1)**j,comb(a,j)) for y in targets
                 for j in [len(x-y)]] for x in dyck]

    basis = gram(dyck)
    determinant = F(1)
    for i in range(d):
        pivot = basis[i][i]
        require(pivot > 0, "Dyck leading minor")
        determinant *= pivot
        for j in range(i+1, d):
            ratio = basis[j][i]/pivot
            for k in range(i+1, d):
                basis[j][k] -= ratio*basis[i][k]
    require(determinant == expected, "lattice volume")
    coefficients = solve(gram(dyck), gram(words))
    require(all(x.denominator == 1 for row in coefficients for x in row),
            "integral lattice basis")


def fixed_coordinates(a, m):
    # Compression to words with m fixed zeros and m fixed ones.
    # Every basis vector is equivalent by permutations. Check the
    # predicted spectral distribution using the squared norm of a
    # degree-(l+1) polynomial, via moments through degree 2(l+1).
    l = a-m
    words = list(map(frozenset, combinations(range(2*l),l)))
    gram = [[F((-1)**j,comb(a,j)) for y in words
             for j in [len(x-y)]] for x in words]

    def tail(b,j):
        return F(comb(2*b,b-j),comb(2*b,b)) if j <= b else F(0)

    spectral = [(tail(l,j)-tail(l,j+1), F(a+1,m+j+1)*tail(m,j))
                for j in range(l+1)]
    vector = [F(1)]+[F(0)]*(len(words)-1)
    for p in range(2*l+3):
        require(vector[0] == sum(w*z**p for w,z in spectral),
                "fixed coordinates spectrum")
        vector = multiply([vector], gram)[0]


def block_weights():
    # Exact probability retained by imposing both the block spin
    # and its highest magnetic number on the matching product law.
    for size in range(1,65):
        for k in range(size//2+1):
            mult = comb(size,k) - (comb(size,k-1) if k else 0)
            require(mult*(size-k+1) == comb(size,k)*(size-2*k+1),
                    "spin multiplicity")
            weight = mult*F(k,size)**k*F(size-k,size)**(size-k)
            require(weight*(size+1)**2 >= 1, "block support")
    # The nonflip part of H_u(z) has determinant linear in z near
    # zero. Absorb positive powers of the receiver probabilities
    # into the coefficients c0,c1 and use squared coordinates.
    for t in (F(1,20), F(17,25), F(2,3), F(10127,15000)):
        p = (1+t)/2
        A, B = (1+3*t)/(4*p), (1-t)/(4*p)
        require(A+B == 1 and A-B == t/p, "nonflip coordinates")
        for z in (F(0),F(1,1000),F(1,3),F(1,2)):
            c0, c1 = 2*(1-z), 3*z
            det = A*B*((c0+c1)**2-(c0-c1)**2)
            require(det == c0*c1*(1-(t/p)**2), "nonflip determinant")


def receiver(a):
    # r=1. Nonzero eigenvalues of the frame operator equal those of its
    # Gram matrix. Projected balanced words at distance 2k have the indicated
    # entry by the singlet expansion on their two halves.
    words = [(set(range(a)) - {i}) | {j} for i in range(a) for j in range(a,2*a)]
    scale = a+1
    gram = [[F((-1)**k,scale*comb(a,k)) for y in words
             for k in [len(x-y)]] for x in words]
    large, small = F(1,a-1), F(1,a+1)
    D = (a-1)**2
    square = multiply(gram, gram)
    cube = multiply(square, gram)
    require(trace(gram) == D*large + small, "receiver trace")
    require(trace(square) == D*large**2 + small**2, "receiver multiplicities")
    require(all(z == (large+small)*y - large*small*x
                for r,s,t in zip(gram,square,cube) for x,y,z in zip(r,s,t)),
            "receiver spectrum")


def environment(a):
    # r=1. The quartet containing site zero varies. Omit the common
    # normalization from each alternating tensor. Nonzero word labels
    # (i,j,k) specify the positions of e1,e2,e3, with e0 elsewhere.
    n = 2*a
    vectors = []
    for tail in combinations(range(1,n), 3):
        vector = {}
        for w in permutations((0,)+tail):
            inversions = sum(w[i] > w[j] for i,j in combinations(range(4),2))
            vector[w[1:]] = (-1)**inversions
        vectors.append(vector)
    f = comb(n-1, 3)
    require(len(vectors) == f, "environment dimension")

    def gram(rows):
        return [[sum(c*y.get(k,0) for k,c in x.items()) for y in rows] for x in rows]

    # Both output letters force their own flip flag. With flag positions
    # j,k fixed, the remaining amplitudes differ only by the sign at i.
    # Strip off the scalar d_0^2 b_0^(n-3) b from the compressed matrix.
    flagged = []
    for vector in vectors:
        row = {}
        for (i,j,k), value in vector.items():
            if j < a <= k:
                row[j,k] = row.get((j,k),0) + (value if i < a else -value)
        flagged.append(row)
    compressed = solve(gram(vectors), gram(flagged))
    D = (a-1)**2
    expected = F(4*f*comb(n-4,a-2),comb(n,a))
    require(trace(compressed) == expected, "environment compression probability")
    require(multiply(compressed,compressed) ==
            [[v*expected/D for v in row] for row in compressed],
            "environment normalized projector")


if __name__ == "__main__":
    binary_bound()
    extra_observation()
    shell_overlap()
    print("Extra observation and shell overlap identities passed.")
    for a in (3,4):
        receiver(a)
        environment(a)
        print(f"n={2*a}, r=1: receiver frame and environment compression passed.")
    for a in range(1,6):
        lattice(a)
        for m in range(1,a+1):
            fixed_coordinates(a,m)
    print("Dyck lattice basis, marked paths and volume passed for n=2,4,6,8,10.")
    print("Fixed coordinate spectra passed for n=2,4,6,8,10.")
    block_weights()
    print("Block spin weights and nonflip determinants passed.")

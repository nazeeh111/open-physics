#!/usr/bin/env python3
"""Exact finite controls for ordered-fields.tex. No Wilson simulation or spectral claim."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random


def multiply(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col))
                       for col in zip(*b)) for row in a)


def apply(a, v):
    return tuple(sum(x*y for x, y in zip(row, v)) for row in a)


def diagonal(d):
    return tuple(tuple(x if i == j else 0 for j in range(len(d))) for i, x in enumerate(d))


def vector_sum(pairs):
    pairs = list(pairs)
    return tuple(sum(c*v[i] for c, v in pairs) for i in range(3))


def matrix_sum(pairs):
    pairs = list(pairs)
    return tuple(vector_sum((c, m[i]) for c, m in pairs) for i in range(3))


def chain(*matrices):
    r = matrices[0]
    for m in matrices[1:]:
        r = multiply(r, m)
    return r


def ordered():
    # E=0,1,2 and k=0,-1,0 are in the cone. Time unit log(2).
    def heat(h):
        return diagonal([1, Q(1, 2)**h, Q(1, 4)**h])

    # (time,space) pairs in units of pi. The first component is the vacuum.
    def shift(x):
        t, z = x
        return diagonal([1, (-1)**((t+z) % 2), 1])

    def pad(h, x):
        return chain(heat(h), x, heat(h))

    def move(x, y):
        return chain(shift(y), x, shift(y))

    v = (1, 0, 0)
    x = (((0, 2, 1), (2, 0, 1), (1, 1, -2)),
         ((1, 2, 1), (0, -1, 3), (1, 0, 1)),
         ((0, 0, 2), (1, 1, 0), (0, 4, 1)))
    assert chain(*x) != chain(*reversed(x))
    for m in x:
        assert pad(4, pad(3, m)) == pad(7, m)
        assert pad(-3, pad(3, m)) == m
    f = (((Q(2, 3), (1, 2)), (Q(1, 3), (0, 0))),
         ((Q(2), (2, 0)), (Q(-1), (3, 2))),
         ((Q(5, 7), (0, 1)), (Q(2, 7), (1, 1))))
    smears = [matrix_sum((w, move(m, y)) for w, y in test) for m, test in zip(x, f)]
    for e, r in [(8, 1), (12, 1), (12, 3), (32, 4)]:
        assert e > 2*r
        def shot(points, initial):
            last = (0, 0)
            factors = []
            for j, (q, m) in enumerate(zip(points, x)):
                diff = tuple(a-b for a, b in zip(q, last))
                factors.extend([heat(e - (initial if j == 0 else 2*r)), shift(diff), pad(r, m)])
                last = q
            return apply(chain(*factors), v)
        def integrate(initial):
            return vector_sum((prod(w for w, _ in term),
                               shot([y for _, y in term], initial))
                              for term in product(*f))
        target = apply(chain(*(m for a in smears for m in (heat(e), a))), v)
        assert integrate(r) == target
        assert integrate(2*r) != target
    print("ordered products with noncommuting letters, signed tests and four pad choices passed")


def signs():
    # The raw mixed component is odd in time. Its reflection need not be minus
    # the sign bit as a function. Only the reflected conditional mean is used.
    values = [Q(1, 3), Q(-5, 7), Q(6, 5), Q(2, 7)]
    for r in range(1, 5):
        y = tuple(values[:r] + values[:r][::-1])
        def moment(means):
            return sum(prod(t * (1 + t*m)/2 for t, m in zip(bits, means))
                       for bits in product((-1, 1), repeat=2*r))
        m = tuple(t/2 for t in y)
        reflected = tuple(-v for v in m[:r]) + m[r:]
        assert moment(m) == prod(m)
        assert moment(reflected) == (-1)**r * moment(m)
        for cal in (Q(-2, 3), Q(1), Q(7)):
            b_t = Q(3, 8)
            assert ((-1)**r * moment(m) / b_t**r ==
                    (-1)**r * prod(cal*t for t in y)/(4*cal**2*b_t)**r)
    # A one-row vacuum can miss a larger disconnected operator eigenvalue.
    omega = (1, 0, 0)
    a = ((0, 1, 0), (1, 0, 0), (0, 0, 3))
    for r in range(1, 9):
        b = chain(*([a]*(2*r)))
        assert apply(b, omega) == omega
        assert apply(b, (0, 0, 1)) == (0, 0, 3**(2*r))
    print("conditional signs, reflection, normalization and a strict root/norm example passed")


def estimates():
    rng = Random(91518)
    for _ in range(150):
        x, y, z, a, b, c = [Q(rng.randrange(-30, 30), rng.randrange(1, 11))
                           for _ in range(6)]
        assert ((x*b-y*a)**2 + (x*c-z*a)**2 + (y*c-z*b)**2 + (x*a+y*b+z*c)**2 ==
                (x*x+y*y+z*z)*(a*a+b*b+c*c))
    for m, n in product(range(15), repeat=2):
        assert (1+m+n) <= 2*(1+n)*(1+abs(m-n))
        if m >= n+2:
            # The inverse is an integral, not entrywise inversion of a matrix.
            for i, j in product(range(3), repeat=2):
                diff = m + Q(i, 3) - n - Q(j, 3)
                assert 0 < 1/diff <= Q(1, m-n-1)
    for k in range(12):
        for denominator in [1, 3, 17]:
            for numerator in range(1+min(500, denominator*2**k)):
                x = Q(numerator, denominator)
                # j is chosen so 4-2*u_j*E >= 0. The exponential factor in
                # the manuscript is therefore at least one, exactly enough.
                delta = max(0, int(x).bit_length()-1)
                j = k-delta
                assert 0 <= j <= k and 4-2*x/2**delta >= 0
                lhs = x**2/(1+x)**12
                assert lhs <= Q(1, 2**(10*delta))
                assert Q(2**(8*k), 2**(10*delta)) == 2**(8*j)*Q(1, 4**delta)
    for q, length, u in product(range(3, 12), (3, 7, 19), (1, 11, 71)):
        a = Q(1, 4*u*length**(q-1))
        for steps in range(1, length*4 + 1):
            y = Q(steps, 4)
            energy = a*y**q
            assert 4*u*energy <= y
        assert 4*u*a*length**q == length
        assert 4*u*(2*a)*length**q > length
    print("curl, rectangular bands, dyadic energy window and logarithmic split passed")


def losing_weight():
    # A compact family indexed by 0 and 1/n. Each sigma_n has an atom
    # covering E=1 and an invisible-in-the-limit atom at E=1/n. It violates
    # the quantitative charge floor even with a uniform ultraviolet bound.
    for n in (10, 100, 1000):
        a = Q(2, n)
        assert Q(1, n) < a
        small_weight = Q(1, n**12)
        assert small_weight < Q(1, n)
        normalized = ((1+1/a)**(-12) +
                      small_weight*Q(1, n*n)*(1 + Q(1, n)/a)**(-12)) / a**10
        assert normalized <= a*a + Q(1, n**4)
    # Finite versions of the phase floor permit use of one phase at every
    # scale below a chosen maximum, with no interchange of max and sum.
    for k in range(1, 31):
        a = Q(1, 2**k)
        m = a/2
        assert all(m < Q(1, 2**j) for j in range(1, k+1))
        v = [Q(i+3, (i+1)**2) for i in range(k)]
        w = [sum((j+1)*v[j] for j in range(l))/l for l in range(1, k+1)]
        assert sum(v) == w[-1] + sum(w[j]/(j+2) for j in range(k-1))
    print("small escaping mass violates the uniform floor, fixed-phase summation passed")


def separated_pairs():
    # Heat on a three-energy model at lengths u=1,2,4 with K=2.
    # Two phases have different amplitudes. The smaller one has tiny weight.
    def heat(u):
        return diagonal([1, Q(1, 2)**u, Q(1, 4)**u])

    def slab(u, scale):
        raw = ((0, scale, 1), (scale, 4, 2), (1, 2, 1))
        b = chain(heat(u), raw, heat(u))
        return multiply(b, b)

    vac = diagonal([1, 0, 0])
    scales = [Q(1, 2), Q(3)]
    pi = [Q(1, 10**12), 1-Q(1, 10**12)]
    words, weights = [1, 2, 4], [Q(1, 16), 2**8*Q(1, 4), 4**8]
    floors = [sum(w*slab(u, s)[0][0] for w, u in zip(weights, words)) for s in scales]
    assert 0 < floors[0] < floors[1]
    moments = [Q(1)]
    for n in range(1, 4):
        full = 0
        for index in product(range(3), repeat=n):
            weight = prod(weights[j] for j in index)
            for s, p in zip(scales, pi):
                candidates = [slab(words[j], s) for j in index]
                exact = chain(*(m for b in candidates for m in (b, vac)))[0][0]
                assert exact == prod(b[0][0] for b in candidates)
                full += weight*p*exact
                if n == 2:
                    def value(d):
                        gap = 2*d-2*words[index[0]]-2*words[index[1]]
                        assert gap > 0
                        return chain(candidates[0], heat(gap), candidates[1])[0][0]
                    assert exact < value(15) < value(10)
        assert full == sum(p*v**n for p, v in zip(pi, floors))
        moments.append(full)
    a = floors[1]
    def quadratic(shift):
        return moments[2+shift]-2*a*moments[1+shift]+a*a*moments[shift]
    assert quadratic(0) > 0
    assert quadratic(1)/quadratic(0) == floors[0]
    assert floors[0] < moments[1] < floors[1]
    print("separated two-phase powers, ordered heat gaps and a polynomial selecting rare support passed")


def adaptive():
    # Intermediate-energy estimate. The exponent 12 includes a loss of
    # two from the weight of the chosen lag in F_k.
    for k in range(10):
        u = 2**k
        for i in range(1, u+1):
            z = Q(i, u)
            j = max(j for j in range(k+1) if 2**j*z <= 1)
            h = 2**j
            assert Q(1, 2) < z*h <= 1
            assert z*z*Q(u**2, h**10) <= 2**10*u**2*z**12
            assert Q(1, 4**(k-j)) * h**8 == Q(h**10, u**2)
    # A family of weights whose smallest phase has vanishing probability.
    for n in range(2, 50):
        probabilities = [Q(1, n*n), Q(n-1, n*n), Q(n-1, n)]
        values = [Q(n**2), Q(1, n), Q(3, n)]
        average = sum(a*b for a, b in zip(probabilities, values))
        p = sum(probabilities[:2])
        good = sum(a for a, b in zip(probabilities[:2], values[:2]) if b <= 2*average/p)
        assert good >= p/2
    print("adaptive dyadic scale and exceptional-phase probability controls passed")


def rank(rows):
    x = [list(map(Q, r)) for r in rows]
    k = 0
    for j in range(len(x[0])):
        pivot = next((i for i in range(k, len(x)) if x[i][j]), None)
        if pivot is None:
            continue
        x[k], x[pivot] = x[pivot], x[k]
        for i in range(k+1, len(x)):
            t = x[i][j] / x[k][j]
            x[i] = [a - t*b for a, b in zip(x[i], x[k])]
        k += 1
    return k


def polarizations():
    pairs = [(i, j) for i in range(4) for j in range(i, 4)]
    def symmetric(i, j):
        return tuple(tuple(int((a, b) in [(i, j), (j, i)]) for b in range(4))
                     for a in range(4))
    def gen(k):
        return tuple(tuple(int((a, b) in [(k, 1), (0, k)]) for b in range(4))
                     for a in range(4))
    def column(i, j, conserved):
        vec = []
        a = symmetric(i, j)
        for k in (2, 3):
            b = multiply(gen(k), a)
            vec.extend(b[c][d]+b[d][c] for c, d in pairs)
        if conserved:
            vec.extend(a[1])
        return vec
    for conserved in [False, True]:
        cols = [column(i, j, conserved) for i, j in pairs]
        assert len(cols) - rank(zip(*cols)) == (1 if conserved else 2)
        assert all(x == 0 for x in cols[0])
    # Rest projectors use the Frobenius metric. An off-diagonal
    # label tests (e_i e_j^t + e_j e_i^t)/2.
    for r, mass, energy in [(3, 4, 5), (12, 5, 13), (20, 21, 29)]:
        s = mass*mass
        assert energy*energy - r*r == s
        boost = ((Q(energy, mass), 0, 0, Q(-r, mass)),
                 (0, 1, 0, 0), (0, 0, 1, 0),
                 (Q(-r, mass), 0, 0, Q(energy, mass)))
        for i in range(1, 4):
            for j in range(i, 4):
                pol = chain(boost, symmetric(i, j), boost)
                assert all(energy*a + r*b == 0 for a, b in zip(pol[0], pol[3]))
        y = Q(s, energy*energy)
        for rho0, rho2 in [(1, 0), (0, 1), (3, 7)]:
            mixed = Q(r*r, s)*rho2 + Q(energy**2*r**2, 3*s*s)*(rho0+2*rho2)
            component = Q(r, 12)*mixed
            assert component == Q(r**3, 12*s*s)*energy**2*(y*rho2 + Q(rho0+2*rho2, 3))
            assert Q(r**4, s)*(Q(1, 2)+Q(1, 2))*rho2*Q(r, 4) == Q(r**5, 4*s)*rho2
    # Write y=1-z^2. Spin-two cancellation gives derivative
    # 5 z^2 (1-z^2) of the kernel in z.
    prev = (Q(0), Q(0))
    for j in range(101):
        z = Q(j, 100)
        y = 1-z*z
        now = (z**3/3, z**3*(y+Q(2, 3)))
        assert 3*z*z*(y+Q(2, 3))-2*z**4 == 5*z*z*y >= 0
        assert now[0] >= prev[0] and now[1] >= prev[1]
        prev = now
    assert Q(120, (2**6)*12) == Q(5, 32)
    print("null invariant ranks, timelike boost, shell normalization and sixth-power kernel passed")


if __name__ == "__main__":
    ordered()
    signs()
    estimates()
    losing_weight()
    separated_pairs()
    adaptive()
    polarizations()

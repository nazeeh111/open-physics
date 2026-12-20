"""Exact controls for logarithmic-effects.tex. Run python3 -ISB.

Finite matrix checks, scaling identities and negative controls only.
No Wilson trajectory, QFT existence or physical gap is inferred.
"""
from fractions import Fraction as F
from itertools import product


def mul(a, b):
    columns = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in columns]
            for row in a]


def sub(a, b):
    return [[x-y for x, y in zip(u, v)] for u, v in zip(a, b)]


def comm(a, b):
    return sub(mul(a, b), mul(b, a))


def diag(d):
    return [[v if i == j else F(0) for j in range(len(d))]
            for i, v in enumerate(d)]


def positive(a):
    """Exact elimination proves strict positive definiteness."""
    if a != [list(row) for row in zip(*a)]:
        raise AssertionError("not symmetric")
    while a:
        pivot = a[0][0]
        if pivot <= 0:
            return False
        a = [[a[i][j] - a[i][0]*a[0][j]/pivot
              for j in range(1, len(a))] for i in range(1, len(a))]
    return True


def columnsq(a):
    return max(sum(t*t for t in row) for row in zip(*a))


def frobsq(a):
    return sum(t*t for row in a for t in row)


def log_commutators():
    # log 2 = 2 atanh(1/3). Bound the omitted terms geometrically.
    lo = sum(2*F(1, 3)**(2*j+1)/(2*j+1) for j in range(9))
    hi = lo + 2*F(1, 3)**19/(1-F(1, 9))
    assert F(69, 100) < lo < hi < F(7, 10)
    passed = 0
    for d, step, trial in product(range(2, 8), [1, 2, 4, 8], range(6)):
        # Positive K, highly nonuniform B, exact square roots.
        k = [[F(1 + ((i+1)*(j+1)*(trial+2)+i+j) % 9, 13)
              if i != j else F(d) for j in range(d)] for i in range(d)]
        assert positive(k)
        exps = [20 + step*i for i in range(d)]
        b = diag([F(1, 4)**j for j in exps])
        invroot = diag([F(2)**j for j in exps])
        t = diag([F(-2*j) for j in exps])  # log B divided by log 2
        s = mul(mul(invroot, comm(k, b)), invroot)
        a = comm(t, comm(k, t))
        assert a == [[-(t[i][i]-t[j][j])**2*k[i][j] for j in range(d)]
                     for i in range(d)]
        # Use a lower bound on the relative norm. Test the quadratic
        # form of 16 ||S||^2 I - [log B,[K,log B]]^2.
        upper = [[x * hi**4 for x in row] for row in mul(a, a)]
        assert positive(sub(diag([16*columnsq(s)]*d), upper))
        # Replacing the relative derivative by the absolute derivative
        # fails for this scaled family even with the constant four.
        assert lo**4 * columnsq(a) > 16*frobsq(comm(k, b))
        passed += 1
    return passed


def kron(a, b):
    return [[x*y for x in u for y in v] for u in a for v in b]


def add(a, b):
    return [[x+y for x, y in zip(u, v)] for u, v in zip(a, b)]


def scale(r, a):
    return [[r*x for x in row] for row in a]


def separated():
    ident = diag([F(1), F(1)])
    k = diag([F(0), F(1)])
    g = [[F(1, 2), F(1, 3)], [F(1, 3), F(1, 2)]]
    h = add(kron(k, ident), kron(ident, k))
    a, b = kron(g, ident), kron(ident, g)
    aa, bb = comm(a, comm(h, a)), comm(b, comm(h, b))
    passed = 0
    for i, j in product(range(-5, 6), repeat=2):
        x = add(scale(i, a), scale(j, b))
        assert comm(x, comm(h, x)) == add(scale(i*i, aa), scale(j*j, bb))
        if i*j:
            y = add(scale(i, a), scale(j, a))
            assert comm(y, comm(h, y)) != scale(i*i+j*j, aa)
        passed += 1
    return passed


def modulation():
    passed = 0
    for k in range(1, 9):
        for i, j in product([0, 1, 31, 100*k-1], repeat=2):
            width = F(1, 100*k)
            offset = (i-j)*width
            for r, s in product([F(0), width/2, width], repeat=2):
                out, incoming = i*width+r, j*width+s
                assert abs(out-incoming-offset)*k <= F(1, 100)
                assert 3-out+offset >= 1  # adjoint to output [3,4)
                if abs(i-j) >= 2:
                    assert abs(out-incoming+offset)*k > F(1, 100)
                passed += 1
    return passed


def shell():
    # Orthogonal rest matrices for the five spin-two polarizations.
    # Normalize with their squared Frobenius norms, avoiding square roots.
    polarizations = [diag([1, -1, 0]), diag([1, 1, -2])]
    for i, j in [(0, 1), (0, 2), (1, 2)]:
        polarizations.append([[F((u, v) in [(i, j), (j, i)]) for v in range(3)]
                              for u in range(3)])
    passed = 0
    for n, mass in product(range(1, 25), [F(1, 7), F(1), F(11)]):
        # A rational boost in the third direction.
        r = F(n, n+1)
        boost = (1+r*r)/(1-r*r)
        velocity_factor = 2*r/(1-r*r)
        p, energy = velocity_factor*mass, boost*mass
        sigma = mass*mass
        assert energy**2 - p**2 == sigma
        weight00 = weightcurl = F(0)
        for a in polarizations:
            weight00 += (velocity_factor**2*a[2][2])**2 / frobsq(a)
            weightcurl += sum((p*velocity_factor*a[2][i])**2
                              for i in range(2)) / frobsq(a)
        assert weight00 == 2*p**4/(3*sigma**2)
        assert weightcurl == p**4/sigma
        # Jacobian of the radial shell measure after dropping 1/(4 pi^2).
        jacobian = p**2 / energy * energy / p
        assert jacobian*weightcurl*sigma**2 == sigma*p**5
        time = p/sigma
        assert time*p >= 1
        assert time*(energy-p) <= F(1, 2)
        assert energy <= 2*p
        assert 2*time*(energy-p) > F(1, 2)  # doubling t can spoil the test
        passed += 1
    return passed


def main():
    print("relative log commutator certificates and absolute failures", log_commutators())
    print("separated double commutators with overlap controls", separated())
    print("modulated energy intervals with sign controls", modulation())
    print("timelike boosted tensor and thin-band identities", shell())


if __name__ == "__main__":
    main()

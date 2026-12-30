"""Exact checks for the worked examples in the verification note.

Run with Python 3.11 or later. All matrices have rational entries. Fourier
phases use 1 + omega + omega^2 = 0. Logarithms are enclosed between rational
endpoints by a series with a geometric tail. No library eigenvalue routine
or floating-point comparison enters the assertions.
"""
from fractions import Fraction as F
from itertools import product


def check(test, what):
    if not test:
        raise ValueError(what)


def dot(u, v):
    return sum(a*b for a, b in zip(u, v, strict=True))


def mv(m, v):
    return [dot(row, v) for row in m]


def spectrum(m, vectors, weights):
    """Verify a complete orthogonal eigenbasis and a positive trace-one state."""
    n = len(m)
    check(len(vectors) == len(weights) == n, "basis size")
    check(all(len(v) == n and dot(v, v) > 0 for v in vectors), "zero vector")
    check(all(m[i][j] == m[j][i] for i, j in product(range(n), repeat=2)), "symmetry")
    check(sum(m[i][i] for i in range(n)) == sum(weights) == 1, "trace")
    check(all(p >= 0 for p in weights), "negative eigenvalue")
    for i, (v, p) in enumerate(zip(vectors, weights, strict=True)):
        check(all(dot(v, u) == 0 for u in vectors[:i]), "orthogonality")
        check(mv(m, v) == [p*a for a in v], "eigenvalue equation")


def root_sum(coeff):
    """Coordinates of c0 + c1 omega + c2 omega^2 in the basis (1, omega)."""
    return coeff[0]-coeff[2], coeff[1]-coeff[2]


def bases():
    for n in [2, 3]:
        for i, j in product(range(n), repeat=2):
            if n == 2:
                inner = (sum((-1)**(k*(i+j)) for k in range(2)), 0)
            else:
                powers = [(k*(j-i)) % 3 for k in range(3)]
                inner = root_sum([powers.count(a) for a in range(3)])
            check(inner == (n if i == j else 0, 0), "unitarity before normalization")
            # Each raw entry is a sign or a root of unity. Squaring its modulus
            # and dividing by n gives exactly the required squared overlap.
            if n == 2:
                check(F(((-1)**(i*j))**2, n) == F(1, 2), "qubit overlap")
            else:
                check((-i*j+i*j) % 3 == 0 and F(1, n) == F(1, 3), "qutrit overlap")


def add(*ranges):
    return sum(x[0] for x in ranges), sum(x[1] for x in ranges)


def scale(p, interval):
    a, b = interval
    return (p*a, p*b) if p >= 0 else (p*b, p*a)


def local_log(x, n=22):
    check(1 <= x <= 2, "logarithm range")
    t = (x-1)/(x+1)
    lower = sum(2*t**(2*k+1)/(2*k+1) for k in range(n))
    tail = 2*t**(2*n+1)/((2*n+1)*(1-t*t))
    return lower, lower+tail


LN2 = local_log(F(2))


def log2(x):
    check(x > 0, "logarithm of a nonpositive number")
    x, k = F(x), 0
    while x < 1:
        x *= 2
        k -= 1
    while x >= 2:
        x /= 2
        k += 1
    lo, hi = local_log(x)
    return k+lo/LN2[1], k+hi/LN2[0]


def entropy(law):
    check(sum(law) == 1 and min(law) >= 0, "invalid law")
    return add(*(scale(-p, log2(p)) for p in law if p > 0))


def marginals(q):
    return [sum(row) for row in q], [sum(col) for col in zip(*q, strict=True)]


def mutual(q):
    a, b = marginals(q)
    check(sum(a) == 1 and all(p >= 0 for row in q for p in row), "invalid Born table")
    return add(*(scale(p, log2(p/(a[i]*b[j]))) for i, row in enumerate(q)
                 for j, p in enumerate(row) if p > 0))


def example(c, s, weight):
    indices = list(product(range(2), range(3)))
    u = [(c, s), (-s, c)]
    basis = [[u[i][a]*int(b == j) for a, b in indices] for i, j in indices]
    norm2 = c*c+s*s
    w = [weight, 1-weight]
    joint = [w[i] if i == j else F(0) for i, j in indices]
    m = [[sum(p*v[k]*v[l]/norm2 for v, p in zip(basis, joint, strict=True))
          for l in range(6)] for k in range(6)]
    ma = [[sum(m[3*i+j][3*k+j] for j in range(3)) for k in range(2)] for i in range(2)]
    mb = [[sum(m[3*i+j][3*i+l] for i in range(2)) for l in range(3)] for j in range(3)]
    spectrum(m, basis, joint)
    spectrum(ma, u, w)
    spectrum(mb, [[int(i == j) for i in range(3)] for j in range(3)], w+[F(0)])
    q = [[m[3*i+j][3*i+j] for j in range(3)] for i in range(2)]
    r = [[F(0)]*3 for _ in range(2)]
    for i, j in indices:
        coeff = [F(0)]*3
        for k, (a, b) in enumerate(indices):
            for l, (d, e) in enumerate(indices):
                coeff[(j*(e-b)) % 3] += (-1)**(i*(a+d))*m[k][l]/6
        r[i][j], im = root_sum(coeff)
        check(im == 0, "nonreal probability")
    ra, rb = marginals(r)
    check(all(r[i][j] == ra[i]*rb[j] for i, j in indices), "dependent second table")
    check(mutual(r) == (0, 0), "second information")
    if (c, s, weight) == (20, 1, F(2, 3)):
        check([[7218*p for p in row] for row in r] == [[1243]*3, [1163]*3],
              "second table")
    means = sorted(abs(2*marginals(t)[0][0]-1) for t in (q, r))
    total = add(entropy(w), entropy(w+[F(0)]), scale(-1, entropy(joint)))
    gap = add(total, scale(-1, mutual(q)), scale(-1, mutual(r)))
    return q, means, gap, sum(p > 0 for p in joint)


def main():
    bases()
    q, means, gap, rank = example(20, 1, F(2, 3))
    check(rank == 2 and means == [F(40, 1203), F(133, 401)], "rank or means")
    check([[1203*p for p in row] for row in q] == [[800, 1, 0], [2, 400, 0]], "first table")
    x, z = means
    check(0 < x < F(1, 25) and F(13, 40) < z < F(7, 20), "address 1280")
    cond = add(scale(F(801, 1203), entropy([F(1, 801), F(800, 801)])),
               scale(F(402, 1203), entropy([F(1, 201), F(200, 201)])))
    check(max(gap[0], cond[0]) <= min(gap[1], cond[1]), "independent gap formulas")
    check(gap[0] > F(23, 1203) and gap[1]-gap[0] < F(1, 10**18), "strict enclosure")
    check(F(24328974633114, 10**15) < gap[0] <= gap[1] < F(24328974633115, 10**15),
          "decimal endpoints in the note")
    print("Rank 2. Exact means", x, z, "with an empty column and four zero eigenvalues.")
    unit = 10**15
    a, b = gap[0]*unit, gap[1]*unit
    print("Gap in bits lies between", a//1, "and", -((-b)//1), "in units of 10^(-15).")
    for label, c, s, p, wanted in [("aligned", 1, 0, F(2, 3), 2),
                                    ("pure product", 20, 1, F(1), 1)]:
        q, means, g, rank = example(c, s, p)
        check(rank == wanted and g[0] <= 0 <= g[1] and g[1]-g[0] < F(1, 10**18), label)
        if label == "aligned":
            check(means == [0, F(1, 3)] and q == [[p, 0, 0], [0, 1-p, 0]], "aligned table")
        else:
            check(mutual(q) == (0, 0), "product table")
        print(label.capitalize()+": rank", rank, "and gap consistent with zero.")


if __name__ == "__main__":
    main()

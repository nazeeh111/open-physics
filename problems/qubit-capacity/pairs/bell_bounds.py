"""Bell-letter Fisher bounds, Kraus measurement and integral tensor volumes.

Use Python 3 and its standard library. The scalar checks and tensor determinants
are exact. The direct Kraus calculation uses double precision.
"""

from fractions import Fraction as F
from itertools import permutations, product
from math import comb, factorial, sqrt

if not __debug__:
    raise RuntimeError("Run checks with Python assertions enabled.")


def plus(*polynomials):
    return [
        sum(x[i] for x in polynomials if i < len(x))
        for i in range(max(map(len, polynomials)))
    ]


def times(*polynomials):
    result = [1]
    for poly in polynomials:
        prod = [0] * (len(result) + len(poly) - 1)
        for i, x in enumerate(result):
            for j, y in enumerate(poly):
                prod[i + j] += x * y
        result = prod
    return result


def verify_fisher():
    t = F(169, 250)
    a, m, n, v = (F(k, 1000) for k in (593, 229, 727, 457))
    assert t * t < v
    assert (1 + 3 * t * t) / 4 < a and (1 - t * t) / (1 + 3 * t * t) > m
    assert (1 + 3 * t) * (1 - t) / (1 + t) ** 2 > ((3 * n - 1) / 2) ** 2
    # Evaluate numerator of Fisher coefficient minus lower bound
    # at x = h y/(1+y), after multiplying by (1+y)**3.
    eps = F(26, 1000)
    err = F(82, 10000)
    assert eps > 3 * err
    for h, r in ((F(1, 2), eps), (F(1), -err)):
        p, q, s = ([(1 - w) / 4, (1 - w) / 4 + h * w] for w in (m, n, v))
        coeffs = plus(
            times([a * m * m], [1, 1], q, s),
            times([(1 - a) * n * n], [1, 1], p, s),
            times([-v * v], [1, 1], p, q),
            times([-r], p, q, s),
        )
        assert all(x > 0 for x in coeffs)
        assert all((c * 8 * 10**15).denominator == 1 for c in coeffs)
        print(
            "Fisher polynomial", h, r, "over 8e15:", [int(c * 8 * 10**15) for c in coeffs]
        )


def verify_measurement(t):
    I = ((1, 0), (0, 1))
    X = ((0, 1), (1, 0))
    Y = ((0, -1j), (1j, 0))
    Z = ((1, 0), (0, -1))
    pauli = (I, X, Y, Z)

    def act(i, j, v):
        return [
            sum(
                pauli[i][a][c] * pauli[j][b][d] * v[2 * c + d]
                for c, d in product(range(2), repeat=2)
            )
            for a, b in product(range(2), repeat=2)
        ]

    def amp(v, w):
        return sum(x.conjugate() * y for x, y in zip(v, w)) / 2

    bell = [act(0, x, (0, 1, -1, 0)) for x in range(4)]
    prob = [(1 + 3 * t) / 4] + [(1 - t) / 4] * 3
    b = (1 - t * t) / 4
    m = sqrt((1 + 3 * t) * (1 - t)) / (1 + t)
    for e in range(4):
        phases = [amp(bell[e], act(i, e ^ i, bell[0])) for i in range(4)]
        assert all(abs(z) == 1 for z in phases)
        for x, y in product(range(4), repeat=2):
            # Project the physical error amplitudes onto one Fourier outcome.
            state = [0j] * 4
            for i in range(4):
                sign = -1 if i and y and i != y else 1
                coef = phases[i].conjugate() * sign * sqrt(prob[i] * prob[e ^ i]) / 2
                vector = act(i, e ^ i, bell[x])
                state = [v + coef * u for v, u in zip(state, vector)]
            if e:
                expected = b * (
                    (1 + m) / 2 if y == x else (1 - m) / 2 if y == x ^ e else 0
                )
            else:
                expected = (1 if y == x else t * t) / 4
            assert abs(amp(state, state) - expected) < 1e-12
            assert abs(abs(amp(bell[e ^ x], state)) ** 2 - expected) < 1e-12
    print("physical Bell measurement at t =", t, "passed")


def tableaux(size):
    # Encode each standard tableau by its successive row choices.
    def extend(shape, word):
        if len(word) == size:
            yield shape, word
        for j in range(3):
            if len(word) < size and (j == 0 or shape[j] < shape[j - 1]):
                step = list(shape)
                step[j] += 1
                yield from extend(tuple(step), word + (j,))

    yield from extend((0, 0, 0), ())


def column_tensor(word, invariant):
    # Sparse integer outer products, without Schur basis transformations.
    columns = {1: [], 2: [], 3: []}
    rows = [[k for k, r in enumerate(word) if r == i] for i in range(3)]
    for j in range(len(rows[0])):
        column = tuple(row[j] for row in rows if j < len(row))
        columns[len(column)].append(column)

    def wedge(indices):
        return {
            p: (-1)
            ** sum(
                p.index(x) > p.index(y)
                for i, x in enumerate(indices)
                for y in indices[i + 1 :]
            )
            for p in permutations(indices)
        }

    tensor = {(-1,) * len(word): 1}

    def place(sites, coordinates):
        result = {}
        for key, c in tensor.items():
            for entry, e in coordinates.items():
                dest = list(key)
                for i, x in zip(sites, entry):
                    dest[i] = x
                result[tuple(dest)] = c * e
        return result

    for height, cols in columns.items():
        if invariant and height < 3:
            coordinates = {}
            for i in range(3):
                vec = wedge(tuple((i + j) % 3 for j in range(height)))
                for x, y in product(vec, repeat=2):
                    coordinates[x + y] = vec[x] * vec[y]
            assert len(cols) % 2 == 0
            for p, q in zip(cols[::2], cols[1::2]):
                tensor = place(p + q, coordinates)
        else:
            for col in cols:
                tensor = place(col, wedge(tuple(range(height))))
    return tensor


def gram_det(basis):
    # Fraction-free Bareiss elimination on the actual Gram matrix.
    m = [[sum(u[i] * v[i] for i in u.keys() & v.keys()) for u in basis] for v in basis]
    if not m:
        return 1
    previous = 1
    for k in range(len(m) - 1):
        assert m[k][k] > 0
        for i in range(k + 1, len(m)):
            for j in range(k + 1, len(m)):
                value = m[i][j] * m[k][k] - m[i][k] * m[k][j]
                assert value % previous == 0
                m[i][j] = value // previous
        previous = m[k][k]
    return m[-1][-1]


def verify_tensors(s):
    bases = {}
    grams = {}
    joint = []
    predicted = F(1)
    for shape, word in tableaux(s):
        bases.setdefault(shape, []).append(column_tensor(word, False))
        factor = F(1)
        mu = [0, 0, 0]
        for j in word:
            mu[j] += 1
            for i in range(j):
                gap = mu[i] - mu[j] + j - i
                factor *= F(gap + 1, gap)
        grams[shape] = grams.get(shape, 1) * factor
        a, b = shape[0] - shape[1], shape[1] - shape[2]
        if a % 2 == 0 and b % 2 == 0:
            # Integrate R11**a R33**b by conditioning on R31.
            h = (a + b) // 2
            gamma_sq = F(
                comb(a, a // 2) * comb(b, b // 2) * factorial(h) ** 2, factorial(2 * h + 1)
            )
            predicted *= factor / gamma_sq
            joint.append(column_tensor(word, True))
    for shape, basis in bases.items():
        assert gram_det(basis) == grams[shape]
    assert gram_det(joint) == predicted
    print("size", s, "verified", len(bases), "shapes and joint invariant rank", len(joint))


def check_projected_example():
    """Direct projection in the eight-qubit computational basis.

    The fourteen noncrossing products of singlets span total spin zero.
    Solve their integer Gram system, without the triplet invariants used
    to compute the predicted overlaps in the paper.
    """

    def matchings(start, stop):
        if start == stop:
            yield ()
        else:
            for partner in range(start + 1, stop, 2):
                for inside in matchings(start + 1, partner):
                    for outside in matchings(partner + 1, stop):
                        yield ((start, partner),) + inside + outside

    def singlets(pairs):
        v = {}
        for choices in product(range(2), repeat=4):
            key = [0] * 8
            for bit, (i, j) in zip(choices, pairs):
                key[i], key[j] = bit, 1 - bit
            v[tuple(key)] = (-1) ** sum(choices)
        return v

    def bell(word):
        # The X triplet is proportional to 00 - 11 and the Y triplet
        # to 00 + 11. All three words have the same overall phase.
        return {
            tuple(b for bit in choices for b in (bit, bit)): (-1)
            ** sum(bit for bit, x in zip(choices, word) if x == "1")
            for choices in product(range(2), repeat=4)
        }

    def dot(x, y):
        return F(sum(x[i] * y[i] for i in x.keys() & y.keys()))

    basis = [singlets(m) for m in matchings(0, 8)]
    assert len(basis) == 14
    targets = [bell(w) for w in ("1122", "1212", "1221")]
    augmented = [[dot(x, y) for y in basis + targets] for x in basis]
    for i in range(14):
        p = augmented[i][i]
        assert p > 0
        augmented[i] = [v / p for v in augmented[i]]
        for j in range(14):
            if j != i:
                m = augmented[j][i]
                augmented[j] = [x - m * y for x, y in zip(augmented[j], augmented[i])]
    for i, x in enumerate(targets):
        assert dot(x, x) == 16
        for j in range(3):
            val = sum(dot(x, u) * row[14 + j] for u, row in zip(basis, augmented)) / 16
            assert val == (F(2, 15) if i == j else F(-1, 30))
    print("Eight-qubit projection verified exactly. Diagonal 2/15, off-diagonal -1/30.")


if __name__ == "__main__":
    check_projected_example()
    verify_fisher()
    for t in (10127 / 15000, 169 / 250, 2 / 3):
        verify_measurement(t)
    for s in range(1, 8):
        verify_tensors(s)

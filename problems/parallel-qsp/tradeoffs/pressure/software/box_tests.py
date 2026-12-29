"""Cross-check the four-site proof with exact polynomial arithmetic.

Run python3 -BSO box_tests.py. With --independent the second derivation
and cover run alone, without importing box_check. Standard library only.
"""

import sys
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import permutations
from math import comb, factorial, lcm


def require(ok, *args):
    if not ok:
        raise ValueError(args)


class Poly:
    """Sparse Laurent polynomials. A monomial is a sorted string of letters.

    Capital U denotes u inverse. The other letters have no relations.
    """

    def __init__(self, x=0):
        if isinstance(x, dict):
            self.terms = {m: v for m, v in x.items() if v}
        elif isinstance(x, Poly):
            self.terms = x.terms
        elif isinstance(x, str):
            self.terms = {x: F(1)}
        else:
            self.terms = {"": F(x)} if x else {}

    def __add__(self, b):
        d = Counter(self.terms)
        d.update(Poly(b).terms)
        return Poly(dict(d))

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -c for m, c in self.terms.items()})

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return b + (-self)

    def __mul__(self, b):
        d = Counter()
        terms = Poly(b).terms.items()
        for m, c in self.terms.items():
            for n, k in terms:
                w = m + n
                t = min(w.count("U"), w.count("u"))
                w = w.replace("U", "", t).replace("u", "", t)
                d["".join(sorted(w))] += c * k
        return Poly(dict(d))

    __rmul__ = __mul__

    def __pow__(self, n):
        require(n >= 0)
        if n == 0:
            return Poly(1)
        y = self ** (n // 2)
        return y * y if not n % 2 else y * y * self

    def coeff(self, key, n):
        return Poly({m.replace(key, ""): c for m, c in self.terms.items() if m.count(key) == n})

    def same(self, q):
        d = self - q
        require(not d.terms, "polynomial disagreement", d.terms)

    def key(self):
        require(all(set(m) <= set("uxy") for m in self.terms), self.terms)
        return {tuple(m.count(k) for k in "uxy"): v for m, v in self.terms.items()}


def variables(names):
    return tuple(map(Poly, names))


def mat(f):
    return [[f(i, j) for j in range(3)] for i in range(3)]


def mul(A, B):
    return mat(lambda i, j: sum(A[i][k] * B[k][j] for k in range(3)))


def operators(V, n, R, Z, a):
    # Use the unnormalized basis 1,X,Q_2. Its multiplication
    # matrices are diagonally similar to the symmetric ones in the article.
    X = [[0, V, 0], [1, n, R], [0, 1, Z]]
    xx = mul(X, X)
    W = mat(lambda i, j: a * xx[i][j] + (F(4, 3) - a) * n * X[i][j] + (2 - a) * V * int(i == j))
    return X, W


def det(A):
    s = Poly()
    for p in permutations(range(3)):
        inv = sum(a > b for i, a in enumerate(p) for b in p[i + 1 :])
        s += (-1) ** inv * A[0][p[0]] * A[1][p[1]] * A[2][p[2]]
    return s


def moments():
    V, n, R, z, a = variables("VnRza")
    X, W = operators(V, n, R, z, a)
    H = [mat(lambda i, j: int(i == j)), X]

    def advance(p, q):
        j, k = mul(X, p), mul(W, q)
        return mat(lambda i, col: 2 * j[i][col] - k[i][col])

    for _ in range(4):
        H.append(advance(H[-1], H[-2]))
    for i in range(1, 4):
        Poly(H[i][0][0]).same(0)
    d = (a * a - 8 * a + 8) * R - F(8, 9) * n * n - 4 * V
    e = (5 * a * a - 20 * a + 16) * z - 2 * (a - 2) * (a - F(8, 3)) * n
    H[4][0][0].same(V * d)
    H[5][0][0].same(2 * n * V * d + V * R * e)
    # For Q_2=0, replace X² by nX+V. Z has conditional mean zero
    # at both values. Only E(Z²) and E(XZ²) remain.
    x, y = variables("xy")
    f = F(4, 3) * n * x + 2 * V + y
    h = [Poly(1), x]
    for _ in range(4):
        h.append(2 * x * h[-1] - f * h[-2])
    M = [Poly(1), Poly(0)]
    for _ in range(4):
        M.append(n * M[-1] + V * M[-2])
    for j in (4, 5):
        y0 = h[j].coeff("y", 0)
        m0 = sum(y0.coeff("x", k) * M[k] for k in range(6))
        m0.same(-V * (F(8, 9) * n * n + 4 * V) * (1 if j == 4 else 2 * n))
        h[j].coeff("y", 2).same(1 if j == 4 else 5 * x)
    print("Moments 1 to 5, both moment relations, and two-value reduction verified")


def polynomial_data():
    u, ui, x, y, r, z = variables("uUxyrz")
    a = 2 - ui
    D = 1 + 4 * u - 4 * u * u
    b, d = 15 - 12 * u * u, 6 + 4 * u
    J = b + d
    V = u * D * y
    R = u**3 * (F(8, 9) * b * b * x + 4 * y)
    n, zeta = b * r, d * r

    # r = sigma/J, r²=u D X_0
    def reduce(p, odd=False):
        h = Poly()
        for m, c in p.terms.items():
            power = m.count("r")
            require(power % 2 == int(odd), m, "parity")
            h += Poly({m.replace("r", ""): c}) * (u * D * x) ** (power // 2)
        return h

    reduce((a * a - 8 * a + 8) * R - F(8, 9) * n * n - 4 * V).same(0)
    ((5 * a * a - 20 * a + 16) * zeta - 2 * (a - 2) * (a - F(8, 3)) * n).same(0)
    X, W = operators(V, n, R, zeta, a)
    # Compute the node polynomial directly from multiplication operators.
    P = det(mat(lambda i, j: z * z * int(i == j) - 2 * z * X[i][j] + W[i][j]))
    C = [reduce(P.coeff("z", 6 - i), i % 2) for i in range(7)]
    C[0].same(1)
    C[1].same(-2 * J)
    C[6].same(reduce(det(W)))
    h, g = -F(1, 2) * C[3], -F(1, 2) * C[5]  # both multiplied by J
    delta = C[2] - C[4]
    # Exclusions from principal minors of I-W and their symmetric sums.
    M = mat(lambda i, j: int(i == j) - W[i][j])
    diag = [-reduce(M[i][i]) for i in range(3)]
    minors = [
        reduce(M[i][j] * M[j][i] - M[i][i] * M[j][j]) for i, j in ((0, 1), (0, 2), (1, 2))
    ]
    exclusions = [sum(diag), sum(minors), -reduce(det(M))] + diag + minors
    trace = exclusions[0] + 3
    require(all(k.count("x") + k.count("y") == 1 for k in trace.terms))
    xx, yy = trace.coeff("x", 1), trace.coeff("y", 1)
    # Verify the explicit node coefficients separately. No division by a possibly zero sigma.
    A, B, L, V0, Z = 2 * u - 1, 1 - F(2, 3) * u, D * x, D * y, ui * R
    H = b * d * L - V0 - Z
    pair = 3 + 2 * exclusions[0] - exclusions[1]
    C[2].same((A * J + B * b) * J * L + 2 * H + 3 * V0)
    C[4].same(pair + 4 * u * V0 * (H - (A * J + 3 * B * b) * d * L))
    h.same((A * J + 2 * B * b) * (b * d * L - Z) + B * b * V0)
    g.same(
        V0
        * (
            (-A * A * d + A * J + 2 * B * b) * H
            + (3 * A * d + J) * V0
            - d * B * b * (2 * A * J + 3 * B * b) * L
        )
    )
    # Here alpha is the nonnegative phase parameter in the article. Multipliers
    # are J(1+alpha)^2, (1+alpha)^3, (1+alpha)^3 respectively.
    t = Poly("t")
    e1 = (J + t * g) * (1 + t) + (J * t + g) * delta - h * (1 + t) ** 2
    e2 = (
        (t - 1) * (1 + t) ** 2
        + (t * C[2] + C[4]) * (1 + t)
        - 4 * u * D * x * (J * t + g) * (J - g)
    )
    e3 = 4 * u * D * x * (J - g) * (J - 2 * g - J * t) - (1 + t) ** 3 - (1 + t) * delta
    E = [e1, e2, e3]
    deg = [2, 3, 3]
    for p, k in zip(E, deg):
        require(max(v.count("t") for v in p.terms) == k)
    body = (
        exclusions
        + [J + h + g]
        + [p.coeff("t", i) for p, k in zip(E, deg) for i in range(k + 1)]
    )
    print("Operator determinant, diagonal minors and node coefficients verified")
    return [p.key() for p in [xx - 15, yy - 1, J]], [p.key() for p in body]


def crossings():
    z, x, y, c, A, m, d, g, H = variables("zxycAmdgH")
    # c = c_1, m=chi and d=D_0
    P = (z**4 - 2 * y * z**3 + d * z * z - 2 * y * z + 1) * (z * z + m * z - A)
    C = [P.coeff("z", 6 - i) for i in range(7)]
    C[1].same(m - 2 * y)
    C[5].same(m + 2 * A * y)
    (C[2] - C[4]).same((d - 1) * (1 + A))

    # Homogenize in 1+A. Here H represents Delta=c_2-c_4.
    def replace(p, k):
        ans = Poly()
        for term, K in p.terms.items():
            j, l, s = [term.count(w) for w in "ymd"]
            rest = Poly({"".join(w for w in term if w not in "ymd"): K})
            ans += (
                rest
                * (F(1, 2) * c * (g - 1)) ** j
                * (c * (A + g)) ** l
                * (1 + A + H) ** s
                * (1 + A) ** (k - j - l - s)
            )
        return ans

    replace(C[1], 1).same(c * (1 + A))
    replace(C[5], 1).same(c * g * (1 + A))
    replace(C[3], 2).same(c * ((1 + A * g) * (1 + A) + (A + g) * H))
    (
        replace(C[4], 2) + (A - 1) * (1 + A) ** 2 + A * H * (1 + A) - c * c * (A + g) * (1 - g)
    ).same(0)
    # (1+A)^2 times the strict derivative inequality.
    replace(4 * y * y + 2 * m * y - d - A, 2).same(
        c * c * (1 - g) * (1 - 2 * g - A) - (1 + A) ** 3 - (1 + A) * H
    )
    # Derivative at a root z with z+1/z=2x. Its sign is that of
    # -sin(theta)^2*(x-x_other)*the displayed real cubic.
    B = [Poly(0), Poly(1)]
    for _ in range(3):
        B.append(2 * x * B[-1] - B[-2])
    (B[4] + m * B[3] - A * B[2]).same(8 * x**3 - 4 * x + m * (4 * x * x - 1) - 2 * A * x)
    # Symmetric case with scaled coefficients c and d
    ((2 + (3 - 2 * d) * c) ** 2 - (c * c + 4 + 4 * c * d)).same(
        4 * (1 - d) * c * (3 + (2 - d) * c)
    )
    print("Factorization, derivative obstruction, symmetric comparison verified")


def compare(bounds, body):
    import box_check as src

    b, w = src.inequalities()
    for a, h in zip(bounds, b, strict=True):
        require(a == h, "trace polynomial")
    factors = [1] * 10
    for k in (2, 3, 3):
        factors.extend(k // comb(k, j) for j in range(k + 1))
    for i, (a, h, c) in enumerate(zip(body, w, factors, strict=True)):
        require({m: v * c for m, v in a.items()} == h, "polynomial", i)
    print("All 24 polynomials in box_check agree coefficient by coefficient")


def exact_instances(body):
    # These rational Jacobi parameters give actual positive conjugate
    # quadratures via the spectral measure of the first basis vector.
    # Positive off-diagonals after diagonal symmetrization imply distinct
    # real parts and nonzero weights. Test both physical radius constraints.
    examples = [
        (0, F(1, 8), F(1, 10), "asymmetric"),
        (0, F(1, 2), F(0), "regular"),
        (1, F(1, 6), F(0), "symmetric negative"),
        (-2, F(1, 4), F(0), "symmetric positive"),
    ]

    def check_example(a, V, sigma, expect):
        u = F(1, 2 - a)
        D = 1 + 4 * u - 4 * u * u
        J = 21 + 4 * u - 12 * u * u
        nu = (15 - 12 * u * u) * sigma / J
        zeta = sigma - nu
        R = (F(8, 9) * nu * nu + 4 * V) / (a * a - 8 * a + 8)
        require(R > 0 and V > 0)
        X, W = operators(V, nu, R, zeta, F(a))
        xx = mul(X, X)

        def val(p):
            require(all(m == "" for m in p.terms))
            return p.terms.get("", F(0))

        def minors(M):
            return (
                [M[i][i] for i in range(3)]
                + [M[i][i] * M[j][j] - M[i][j] * M[j][i] for i, j in ((0, 1), (0, 2), (1, 2))]
                + [val(det(M))]
            )

        require(min(minors(mat(lambda i, j: W[i][j] - xx[i][j]))) > 0)
        require(min(minors(mat(lambda i, j: int(i == j) - W[i][j]))) >= 0)
        z = Poly("z")
        P = det(mat(lambda i, j: z * z * int(i == j) - 2 * z * X[i][j] + W[i][j]))
        c = [val(P.coeff("z", 6 - i)) for i in range(7)]
        what = (
            "asymmetric"
            if c[1]
            else "regular"
            if not c[2]
            else "symmetric negative"
            if c[2] < 0
            else "symmetric positive"
        )
        require(what == expect)
        x = sigma * sigma / (u * D * J * J)
        y = V / (u * D)
        e = [sum(v * u**i * x**j * y**k for (i, j, k), v in h.items()) for h in body]
        require(max(e[:9]) <= 0 and e[9] > 0)
        require(alpha_cover([e[10:13], e[13:17], e[17:21]]) > 0)
        if sigma:
            require(c[1] == -2 * sigma and c[1] * e[9] == J * (c[1] + c[3] + c[5]))
        print(
            what,
            "c1",
            c[1],
            "c2",
            c[2],
            "min principal minor of I-W",
            min(minors(mat(lambda i, j: int(i == j) - W[i][j]))),
        )

    for example in examples:
        check_example(*example)
    require(alpha_cover([[0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]) == 0)
    require(alpha_cover([[1, -2, 1], [0, 0, 0, 0], [0, 0, 0, 0]]) == 0)
    print("Zero and isolated equality correctly fail strict positivity")


def homogenize(d, a, b, c, e):
    """Transform a degree d polynomial to (b+e*t)^d p((a+c*t)/(b+e*t)).

    Returns integer rows, one per output coefficient. This formula also
    covers an infinite right endpoint c/e when e=0.
    """
    out = []
    for j in range(d + 1):
        row = []
        for i in range(d + 1):
            value = 0
            for h in range(max(0, j - (d - i)), min(j, i) + 1):
                value += (
                    comb(i, h)
                    * comb(d - i, j - h)
                    * a ** (i - h)
                    * c**h
                    * b ** (d - i - j + h)
                    * e ** (j - h)
                )
            row.append(value)
        out.append(row)
    return out


def scale_rows(polys):
    """A common integer scale includes X=x/5 and Y=3*y."""
    L = lcm(*(v.denominator for h in polys for v in h.values()))
    N = max(i for h in polys for i, j, k in h)
    X = max(j for h in polys for i, j, k in h)
    out = []
    for h in polys:
        p = {}
        for (i, j, k), v in h.items():
            require(j + k <= 5)
            c = v.numerator * (L // v.denominator) * 5 ** (X - j) * 3**k
            p.setdefault((j, k), []).append((i, c))
        out.append(p)
    return N, out


def reduce_u(prep, i, n):
    """For u in 151/125*[i/n,(i+1)/n], bound each coefficient in x,y.
    Homogenizing u with denominator proportional to 1+t, t nonnegative,
    gives a coefficient ratio against (1+t)^N. Use the minimum ratio.
    """
    N, rows = prep
    H = homogenize(N, 151 * i, 125 * n, 151 * (i + 1), 125 * n)
    H = [[v * factorial(j) * factorial(N - j) for v in row] for j, row in enumerate(H)]

    def lower(poly):
        return min(sum(c * row[k] for k, c in poly) for row in H)

    return [[(j, k, lower(poly)) for (j, k), poly in row.items()] for row in rows]


@cache
def alpha_transforms(a, b, c, d):
    return [homogenize(n, a, b, c, d) for n in (2, 3)]


def alpha_cover(groups, a=0, b=1, c=1, d=0, depth=0):
    """Cover alpha in [a/b,c/d]. Split the extended positive real line
    by Farey mediants, independently of the omega halves in box_check.
    """
    two, three = alpha_transforms(a, b, c, d)
    ends = [False, False]
    for p, T in zip(groups, (two, three, three), strict=True):

        def positive(row, p=p):
            return sum(x * y for x, y in zip(row, p, strict=True)) > 0

        left, right = positive(T[0]), positive(T[-1])
        ends[0] |= left
        ends[1] |= right
        if left and right and all(positive(row) for row in T[1:-1]):
            return 1
    if not all(ends) or depth >= 10:
        return 0
    u, v = a + c, b + d
    left = alpha_cover(groups, a, b, u, v, depth + 1)
    if not left:
        return 0
    right = alpha_cover(groups, u, v, c, d, depth + 1)
    return left + right if right else 0


def validate(rows, limit):
    """Use normalized x and y in [0,1]. Each accepted leaf contributes
    exactly its area to the accounting check. Monomial order is monotone
    on this square.
    """
    tally = Counter()

    def visit(i, j, h):
        tally["visited"] += 1
        scale = 1 << h

        def eval_row(row):
            return sum(
                c * (i + int(c < 0)) ** a * (j + int(c < 0)) ** b * scale ** (5 - a - b)
                for a, b, c in row
            )

        if any(eval_row(p) > 0 for p in rows[:9]):
            tally["excluded"] += 1
        elif eval_row(rows[9]) > 0 and (
            parts := alpha_cover(
                [list(map(eval_row, r)) for r in (rows[10:13], rows[13:17], rows[17:21])]
            )
        ):
            tally["proven"] += 1
            tally["alpha_intervals"] += parts
        elif h < limit:
            return all(visit(2 * i + p, 2 * j + q, h + 1) for p in (1, 0) for q in (1, 0))
        else:
            return False
        tally["area"] += 4 ** (limit - h)
        tally["depth"] = max(tally["depth"], h)
        return True

    if not visit(0, 0, 0):
        return None
    require(tally.pop("area") == 4**limit)
    return tally


def cover(bounds, body):
    small = scale_rows(bounds)
    large = scale_rows(body)
    tally = Counter()
    total = F(0)

    def verify_interval(i, n):
        nonlocal total
        b = reduce_u(small, i, n)
        require(all(len(row) == 1 and row[0][:2] == (0, 0) for row in b))
        require(b[0][0][2] >= 0 and b[1][0][2] >= 0 and b[2][0][2] > 0, i, n, "trace")
        result = validate(reduce_u(large, i, n), min(n.bit_length() + 2, 13))
        if result is None:
            require(n < 16 * 3**5, "coverage unresolved", i, n)
            for j in range(3):
                verify_interval(3 * i + j, 3 * n)
        else:
            deepest = result.pop("depth")
            tally.update(result)
            tally["depth"] = max(tally["depth"], deepest)
            tally["pieces"] += 1
            tally["largest_den"] = max(tally["largest_den"], n)
            total += F(1, n)

    # 16 base intervals, refined by thirds where necessary.
    for i in reversed(range(16)):
        verify_interval(i, 16)
    require(total == 1, "cover measure")
    print("Independent strict sign cover succeeded", dict(tally))


def transformations():
    """Check basis conversion and both halves by direct rational evaluation."""
    import box_check as src

    def eval_row(coeffs, z):
        n = len(coeffs) - 1
        return sum(c * comb(n, i) * z**i * (1 - z) ** (n - i) for i, c in enumerate(coeffs))

    samples = [F(0), F(1, 13), F(1, 2), F(11, 13), F(1)]
    for n in range(24):
        base = [(-1) ** i * (2 * i + 3) ** 3 for i in range(n + 1)]
        left, right = src.halves(base)
        for t in samples:
            require(eval_row(left, t) == (1 << n) * eval_row(base, t / 2), "left half", n)
            require(
                eval_row(right, t) == (1 << n) * eval_row(base, (1 + t) / 2), "right half", n
            )

    for collection in src.inequalities():
        rows = src.power_to_u(collection)
        L = lcm(*(a.denominator for p in collection for a in p.values()))
        nu = max(i for p in collection for i, j, k in p)
        nx = max(j for p in collection for i, j, k in p)
        scale = L * 5**nx * 125**nu * factorial(nu)
        for z in samples:
            t = F(151, 125) * z
            for (index, j, k), coeffs in rows:
                p = collection[index]
                direct = sum(a * t**i for (i, h, r), a in p.items() if (h, r) == (j, k))
                require(
                    eval_row(coeffs, z) == scale * direct * F(3**k, 5**j),
                    "conversion",
                    index,
                    j,
                    k,
                )
    print("Basis conversion and both halves verified through degree 23")


def negative_controls():
    import box_check as src

    bounds, body = src.inequalities()
    count = 0

    def reject(message, f, *args):
        nonlocal count
        try:
            f(*args)
        except ArithmeticError as error:
            require(str(error).startswith(message), "unexpected error", error)
            count += 1
            return
        raise ValueError("negative control accepted", message)

    reject("invalid power", pow, src.Poly(1), -1)
    reject("invalid power", pow, src.Poly(1), True)
    reject("inexact constant", src.Poly, 0.5)
    reject("invalid exponents", src.power_to_u, [src.Poly({(-1, 0, 0): 1})])
    reject("inexact coefficient", src.power_to_u, [src.Poly({(0, 0, 0): 0.5})])
    reject("empty Bernstein row", src.halves, [])
    reject("missing or zero polynomial", src.power_to_u, [src.Poly()])
    reject("trace test count", src.check_trace, bounds[:-1])
    reject(
        "trace bound has extra variables",
        src.check_trace,
        [src.Poly({(1, 0, 1): 1}), *bounds[1:]],
    )
    reject("unproved trace bound", src.check_trace, [-bounds[0], *bounds[1:]])
    # A zero of J at u=0 would invalidate the strict alternative.
    reject("unproved trace bound", src.check_trace, [*bounds[:2], src.Poly({(1, 0, 0): 1})])
    reject("box test count", src.verify, bounds, body[:-1])
    reject("wrong number", src.positive_piece, [1] * 10)
    reject("total degree", src.square, [((0, 4, 2), [1])], 0, Counter())
    reject("unproved interval", src.verify, bounds, body, 4)
    reject("unproved interval", src.verify, bounds, [*body[:9], -body[9], *body[10:]])
    reject("unproved interval", src.verify, bounds, [*body[:10], *[src.Poly(-1)] * 11])
    # Touching zero inside the interval or at an endpoint must fail.
    for row in ([1, -1, 1], [0, 1, 1], [1, 1, 0]):
        require(not src.positive_piece(list(row) + [-1] * 8), "missed zero")
        count += 1
    # Neither row works everywhere. Their positive portions overlap.
    changing = [3, 1, -1] + [-1, 1, 3, 5] + [-1] * 4
    require(
        not src.positive_piece(changing, 0) and src.positive_piece(changing, 1),
        "different witnesses on the two halves",
    )
    print("Rejected", count, "negative controls and verified a change of witness")


def main():
    require(sys.argv[1:] in ([], ["--independent"]), "optional flag is --independent")
    independent = bool(sys.argv[1:])
    moments()
    crossings()
    bounds, body = polynomial_data()
    exact_instances(body)
    if not independent:
        compare(bounds, body)
        transformations()
        negative_controls()
    cover(bounds, body)


if __name__ == "__main__":
    main()

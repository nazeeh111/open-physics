"""Small exact tests for all four C++ programs and for the shifted expansion.

Derived from the independent verification of the integer implementation.
These tests use the source files from this checkout. They are separate
from the large proof instances and use no third-party Python packages.
"""

import os
import runpy
import subprocess
from collections import Counter
from contextlib import ExitStack
from fractions import Fraction as Q
from functools import cache
from io import StringIO
from itertools import permutations, product
from pathlib import Path
from random import Random
from struct import pack
from tempfile import NamedTemporaryFile, TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASE = "certificate/expanded/"


def matrix(P, A):
    rng = Random(1579)
    D = L = 10**15
    assert P["L"] == L and P["D"] == D and P["UNIT"] == 10**40
    assert P["SCALE"] == 10**60 and Q(P["TARGET"], 10**12) == Q("2.2995589536")
    count = 0
    for n in (1, 2, 3, 5):
        for m in range(1, n + 1):
            for power in (0, 5, 129):

                def val(power=power):
                    return rng.randrange(-(2**power), 2**power + 1)

                def mat(n, m):
                    return [[val() for _ in range(m)] for _ in range(n)]

                f, t, c = mat(n, n), mat(n, m), mat(m, m)
                d = [(val(), 1 + i) for i in range(n)]
                diag = [z * k for z, k in d]
                keep = sorted(rng.sample(range(n), m))
                w = P["weights"](f, diag, keep, t, c)
                assert w == A["column_weights"](f, d, t, c, keep)
                # Evaluate the claimed completing-square identity on scalar inputs.
                # The identity holds for arbitrary E, including indefinite H.
                for _ in range(5):
                    z = [val() for i in range(n)]
                    x = [z[i] for i in keep]
                    shift = [
                        L * z[i] - sum(t[i][a] * x[a] for a in range(m))
                        for i in range(n)
                    ]

                    def gram(v, F):
                        return sum(
                            sum(a * b for a, b in zip(v, col, strict=True)) ** 2
                            for col in zip(*F, strict=True)
                        )

                    def H(v, f=f, diag=diag, n=n):
                        return 4 * (
                            gram(v, f) - sum(diag[i] * v[i] ** 2 for i in range(n))
                        )

                    correction = sum(
                        z[i] * w[i][j] * x[j] for i in range(n) for j in range(m)
                    )
                    assert L**2 * H(z) - correction == H(shift) + D**2 * gram(x, c)
                    count += 1
    print("pass scalar completion identities", count)


def axis_check(V):
    perms = list(permutations((1, 2, 3)))

    def vals(p):
        i, j, k = p
        return (
            1,
            2 if i == 1 else -1,
            (j == 1) - (k == 1),
            1 if p in ((1, 2, 3), (2, 3, 1), (3, 1, 2)) else -1,
        )

    assert [sum(abs(vals(p)[i]) for p in perms) for i in range(4)] == [6, 8, 4, 6]
    for p in perms:
        assert vals(p) == tuple(V["weight"](i, (0,) + p) for i in range(4))
        total = 0
        for h in perms:
            hg = tuple(h[n - 1] for n in p)
            total += sum(a * b * c for a, b, c in zip(vals(h), vals(hg), (1, 1, 3, 1)))
        assert total == 36 * (p == (1, 2, 3))
    print("pass six axis identities and norms")


# Basis coordinates use the manuscript's lower-strategy inverse permutations.
def swap3(i):
    return ((i & 4) >> 1) | ((i & 2) << 1) | (i & 1)


id8 = tuple(range(8))
p8 = (0, 1, 2, 4, 7, 5, 6, 3)
q8 = tuple(swap3(p8[swap3(i)]) for i in id8)
inverse = ((id8, id8), (p8, q8), (q8, p8), (id8, id8))


def bell_support(index):
    x, v = divmod(index, 16)
    privA, privB = divmod(v % 4, 2)
    rows = []
    for ref in range(4):
        a = (ref & (3 - x)) | ((v // 4) & x)
        b = (ref & x) | ((v // 4) & (3 - x))
        rows.append((ref, inverse[x][0][2 * a + privA], inverse[x][1][2 * b + privB]))
    return frozenset(rows)


supports = [bell_support(i) for i in range(64)]


def check_lower():
    classes = ((31, 47), (3, 12, 51, 60), (19, 28, 35, 44))
    sums = ((4, 0, 2), (0, 5, 4), (1, 4, 5))
    for i, row in enumerate(supports):
        assert len(row) == 4
        actual = tuple(sum(len(row & supports[j]) for j in c) for c in classes)
        expected = next((s for s, c in zip(sums, classes) if i in c), (0, 0, 0))
        assert actual == expected, (i, actual)
    print("pass all 64 lower-strategy rows, including zeros")


# Apply a letter on a basis state without any canonicalization.
# Pauli columns are listed directly as output bit and phase.
pauli = (((0, 1), (1, 1)), ((1, 1), (0, 1)), ((1, 1j), (0, -1j)), ((0, 1), (1, -1)))


@cache
def action2(mask, z):
    a, p = pauli[mask // 4][z // 2]
    b, q = pauli[mask % 4][z % 2]
    return 2 * a + b, p * q


@cache
def step(k, side, letter):
    ref, aa, bb = k
    q, mask = divmod(letter, 16)
    ref, s = action2(mask, ref)
    inv = inverse[q][side]
    out = inv.index(bb if side else aa)
    z, t = action2(mask, out // 2)
    h = inv[2 * z + out % 2]
    alpha = s.conjugate() * t
    assert alpha in (-1, 1)
    return (ref, aa if side else h, h if side else bb), int(alpha.real)


def evaluate(L, R, word):
    if len(R) > len(L):
        return evaluate(R, L, word[::-1])
    total = 0
    for k, z in R.items():
        for side, letter in word[::-1]:
            k, phi = step(k, side, letter)
            z *= phi
        total += L.get(k, 0) * z
    return total


@cache
def symmetries():
    tables = []
    for party, slot in product((0, 1), repeat=2):
        order = [0, 2, 1, 3] if slot else [0, 1, 2, 3]
        q = [3 - x if party else x for x in order]
        for p, r in product(permutations((1, 2, 3)), repeat=2):
            p, r = (0,) + p, (0,) + r
            k = []
            for i in range(64):
                a, b = divmod(i % 16, 4)
                if slot:
                    a, b = b, a
                k.append(16 * q[i // 16] + 4 * p[a] + r[b])
            tables.append((q, party, k))
    return tables


def test_vectors():
    # Independent, non-extremal integer Bell vectors so J^+ and J^- can differ.
    rng = Random(43171)
    g = []
    for x in range(4):
        v = Counter()
        for i in rng.sample(range(16), 6):
            c = rng.choice((-5, -3, -1, 2, 4))
            for k in supports[16 * x + i]:
                v[k] += c
        g.append(v)
    S = Counter()
    for v in g:
        S.update(v)
    tests = []
    for x in range(4):
        # Each support is an unnormalized Bell vector of squared norm 4.
        # The resulting vector is 16 P_x S, obtained without a Pauli expansion.
        projected = Counter()
        for v in supports[16 * x : 16 * x + 16]:
            coeff = 4 * sum(S[k] for k in v)
            if coeff:
                for k in v:
                    projected[k] += coeff
        tests.append(projected)
    return g, tests


def orientations(P, A):
    V = P["V"]
    g, T = test_vectors()

    @cache
    def avg(tag, side=None):
        x, y, a, b = tag
        z = 0
        for q, swap, name in symmetries():
            w = [(swap, name[t]) for t in a] + [(1 - swap, name[t]) for t in b]
            lhs = T[q[x]] if side == 1 else g[q[x]]
            rhs = T[q[y]] if side == 0 else g[q[y]]
            z += evaluate(lhs, rhs, w)
        return z

    specimens = [
        (0, 1, (20, 4), (40,)),
        (0, 1, (33,), (50,)),  # X/Y in slot 2
        (0, 1, (20, 1), (40,)),
        (0, 1, (20, 5), (56,)),
        (0, 1, (20, 5), (53,)),
        (0, 1, (33,), (49,)),
        (0, 3, (20,), (40,)),
        (1, 2, (5,), (58,)),
    ]
    tested = set()
    count = 0
    for tag in specimens:
        x, y, a, b = tag
        V["checked_key"](tag)
        phase = V["sign"](V["charge"](a), V["charge"](b))
        vals = avg(tag), avg(tag, 0), avg(tag, 1)
        assert vals[2] == phase * avg((y, x, a[::-1], b[::-1]), 0)
        if vals[2] and vals[1] != vals[2]:
            tested.add(phase)
        for side in [0, 1]:
            w = 11 if side else -7
            data = {
                "eigen": [(tag, side, w)],
                "zeros": [],
                "masses": [0, 0],
                "at": 2299558953600,
            }
            primary, slope = P["equations"](data)
            alt = Counter()
            assert A["eigen"](alt, data) == slope == 16 * abs(w)
            assert alt == primary
            got = sum(c * avg(k) for k, c in primary.items() if c)
            expected = w * 10**40 * (vals[1 + side] - 16 * Q("2.2995589536") * vals[0])
            assert got == expected, (tag, side, got, expected)
            count += 1
        print("physical witness", tag, "adjoint", phase, "unnormalized M,J+,J-", *vals)
    assert tested == {-1, 1}
    assert count >= 10
    print("pass physically evaluated oriented equations", count)


def tensor_coefficients(tag):
    # Only one physical slot is used in these specimens.  A rank-four
    # isotropic tensor can be tested against each delta pairing separately.
    x, y, a, b = tag
    assert (x, y) == (0, 1) and all(k % 4 == 0 for k in a + b)
    letters = [k % 16 // 4 for k in a + b]

    def apply(seq, seed):
        phase = 1
        for axis in reversed(seq):
            seed, u = pauli[axis][seed]
            phase *= u.conjugate()
        return seed, phase

    # Derive the merged referee axis and scalar from matrix columns.
    for ref in range(4):
        out, s = apply(letters, 0)
        t, r = apply([ref], 0)
        if t != out:
            continue
        phase = s * r.conjugate()
        if all(
            apply(letters, i) == (apply([ref], i)[0], phase * apply([ref], i)[1])
            for i in (0, 1)
        ):
            break
    else:
        raise AssertionError(letters)
    assert phase in (-1, 1)
    u, v, w, z = ([ref] if ref else []) + letters
    return tuple(
        int(phase.real) * int(x)
        for x in (u == v and w == z, u == w and v == z, u == z and v == w)
    )


def rotation_checks(P, A):
    V = P["V"]
    count = [0, 0]
    for seq in [(1, 1, 1, 1), (1, 1, 2, 2), (1, 2, 1, 2), (1, 2, 2, 1)]:
        four = (0, 1, tuple(16 * ((i + 1) % 2) + 4 * v for i, v in enumerate(seq)), ())
        u, v, w = (1 if t == seq[1] else 2 for t in seq[1:])
        three = (0, 1, (16 + 4 * u, 4 * v), (48 + 4 * w,))
        for tag in (four, three):
            V["checked_key"](tag)
            for k, rows in enumerate((V["derivatives"](tag), A["V"]["rotations"](tag))):
                for row in rows:
                    if not row:
                        continue
                    for i in range(3):
                        assert (
                            sum(
                                val * tensor_coefficients(child)[i]
                                for child, val in row.items()
                            )
                            == 0
                        )
                    count[k] += 1
    assert min(count) > 0
    print(
        "pass rank-four tensor checks, nonempty derivative and finite relations", *count
    )


def fixture():
    rng = Random(49711)
    rows = [
        ((0, [], []), 0, 0),
        ((1, [1], [50]), 0, 1),
        ((0, [20], [40]), 1, 0),
        ((2, [5, 33], [19]), 1, 3),
        ((0, [20, 1], [40]), 2, 0),
        ((2, [20, 8], [49]), 3, 0),
        ((1, [5], [58]), 1, 2),
        ((2, [20, 1], [50]), 3, 3),
    ]

    def matrix(n, m, scale):
        return [[scale * rng.randint(-13, 13) for _ in range(m)] for _ in range(n)]

    inc = [[0, 1, [20], [40]], [1, 2, [5], [53]], [2, 0, [33], [50]], [3, 1, [4], [36]]]
    joint = []
    for mask, mode, gates in [
        (
            0,
            "skew",
            [[1, 2, [17, 49]], [1, 2, [49, 17]], [0, 0, [20, 4]], [0, 0, [4, 20]]],
        ),
        (1, "sym", [[0, 1, [1]], [1, 1, [49]]]),
        (5, "bob", [[1, 0, [53]], [1, 2, [17, 36]]]),
    ]:
        F = matrix(len(gates), 3, 13)
        if mode == "skew":
            for j in (1, 3):
                F[j] = [-v for v in F[j - 1]]
        joint.append([mask, mode, gates, inc, F + matrix(len(inc), 3, 1600)])
    return {
        "scale": 10**15,
        "squares": [[rows, matrix(len(rows), len(rows), 2**40)] for _ in range(6)],
        "centers": [[[1, 1, 12, 3, 4, 1], rows, matrix(len(rows), 4, 32)]],
        "variations": [[0, [[2, [17, 49]], [0, [49, 17]], [3, []]], matrix(3, 3, 103)]],
        "joint": joint,
        "equations": [
            ["eig", [0, 1, [33], [50]], 17],
            ["skew", [2, [], [17, 49]], -143],
            ["rotation", [[0, 1, [20, 4], [52]], 1, 2, 4, 0], 101],
        ],
    }


def temporary_file(folder, stack):
    with NamedTemporaryFile(dir=folder, delete=False) as f:
        path = Path(f.name)
    stack.callback(path.unlink, missing_ok=True)
    return path


def build(f, folder, stack):
    path = temporary_file(folder, stack)
    cmd = ["clang++", "-std=c++17", "-O3", "-x", "c++", "-", "-o", str(path)]
    if f.endswith("/diagonal.cpp"):
        cmd += ["-Wall", "-Wextra", "-Werror"]
    else:
        cmd += ["-ftrapv"]
    subprocess.run(
        cmd,
        input=(ROOT / f).read_text(),
        text=True,
        check=True,
        env=dict(os.environ, TMPDIR=str(folder)),
    )
    return path


def diagonal_check(binary):
    def encode(f, d):
        words = [1, len(f), len(f[0])] + [t for row in d + f for t in row]
        return pack("<" + "q" * len(words), *words)

    # Nontrivial scale, negative off-diagonal, mixed signed debits.
    f = [
        [2**43 + 17, -413, 2178],
        [2**41 - 1, 2**42, -7007],
        [-(2**41), 2**39, 2**41 + 9],
    ]
    d = [[-(2**62), 65536], [2**52, 113], [2**53, 31]]
    H = [
        [
            sum(a * b for a, b in zip(row, col)) - (i == j) * d[i][0] * d[i][1]
            for j, col in enumerate(f)
        ]
        for i, row in enumerate(f)
    ]
    shift = max(H[i][i] for i in range(len(H))).bit_length() - 60
    for rev in [False, True]:
        order = list(range(len(H)))
        if rev:
            order.reverse()
        M = [
            [int(Q(H[i][j], 2**shift)) - (i == j) * len(H) for j in order]
            for i in order
        ]
        pivots = []
        while M:
            a = M[0][0]
            assert a > 0
            pivots.append(a)
            indexes = range(1, len(M))
            M = [
                [
                    M[i][j] - int(Q(M[i][0] * M[0][j], a)) - (i == j) * len(indexes)
                    for j in indexes
                ]
                for i in indexes
            ]
        text = subprocess.check_output(
            [str(binary)] + (["--reverse"] if rev else []), input=encode(f, d)
        ).decode()
        assert text.endswith(f"shift {shift} minimum pivot {min(pivots)}\n"), text
    for f, d, err in [
        ([[2**44]], [[1, 1]], "factor range"),
        ([[12, 0], [12, 0]], [[0, 1], [0, 1]], "nonpositive pivot"),
        ([[9]], [[81, 1]], "nonpositive diagonal"),
        ([[50]], [[1, 65537]], "scale"),
    ]:
        p = subprocess.run(
            [str(binary)], input=encode(f, d), capture_output=True, check=False
        )
        assert p.returncode and err in p.stderr.decode()
    print("pass diagonal shifts, minima in both orders and four rejection cases")


def cpp(P, A):
    C, V = P["BASE"], P["V"]
    example = fixture()
    ordinary = Counter()
    for b in example["squares"]:
        V["squares"](ordinary, b)
    out = ordinary.copy()
    for x, y in product(range(4), repeat=2):
        C["emit"](out, x, y, (), (), example["scale"] ** 2)
    for kind, fn in [
        ("centers", "middle"),
        ("variations", "variation"),
        ("joint", "joint"),
        ("equations", "equation"),
    ]:
        for b in example[kind]:
            C[fn](out, b)
    labels = sorted(out)
    for t in labels:
        V["checked_key"](t)
    example["labels"] = labels
    tab = StringIO()
    print(len(labels), file=tab)
    for x, y, a, b in labels:
        print(x, y, len(a), len(b), *a, *b, file=tab)
    tags = tab.getvalue()
    print(len(example["squares"]), file=tab)
    for desc, f in example["squares"]:
        print(len(f), len(f[0]), file=tab)
        for ((x, a, b), i, j), row in zip(desc, f):
            print(x, i, j, len(a), len(b), *a, *b, *row, file=tab)
    with ExitStack() as stack:
        folder = Path(stack.enter_context(TemporaryDirectory()))

        def run(f, raw):
            p = subprocess.run(
                [str(build(f, folder, stack))],
                input=raw,
                check=False,
                text=True,
                capture_output=True,
            )
            assert p.returncode == 0, p.stderr
            return p.stdout

        diagonal_check(build("checks/diagonal.cpp", folder, stack))
        z = run("certificate/extended/orbit.cpp", tab.getvalue())
        assert z == "".join(f"{ordinary[k]}\n" for k in labels)
        physical = temporary_file(folder, stack)
        A["A"]["write_table"](example, physical)
        z = run(BASE + "physical.cpp", physical.read_text())
        assert z == "".join(f"{out[k]}\n" for k in labels)
        r = run("checks/rotations.cpp", tags)
        actual = []
        for line in r.splitlines():
            i, *v = map(int, line.split())
            actual.append((i, dict(zip(v[::2], v[1::2]))))
        pos = {tag: j for j, tag in enumerate(labels)}
        expect = list(A["V"]["python_rows"](labels, pos, range(len(labels))))
        assert actual == expect and actual
        print(
            "pass C++ ordinary and full physical ledger entries",
            len(labels),
            "including all three variation modes, rotations",
            len(actual),
        )


def integrated_shift(P, A):
    rng = Random(1114)

    def random_matrix(n, m):
        return [[rng.randrange(-110, 111) for j in range(m)] for i in range(n)]

    short = [
        ((0, [], []), 0, 0),
        ((1, [1], []), 0, 1),
        ((0, [], [40]), 1, 0),
        ((2, [5], []), 1, 1),
        ((1, [], [53]), 0, 1),
        ((3, [20], []), 0, 0),
    ]
    long = [((0, [20, 4], [40]), 3, 0), ((2, [5], [53]), 1, 1)]
    p = {
        "blocks": [],
        "masses": [-3, 2],
        "at": P["TARGET"],
        "eigen": [((0, 1, (33,), (50,)), 1, -9)],
        "zeros": [["eig", (0, 1, (33,), (50,)), 5]],
    }
    blocks = []
    for m in (34, 18, 6):
        n = m + 2
        rows = [short[i % 6] for i in range(m)] + long
        rng.shuffle(rows)
        f = random_matrix(n, n)
        d = [(rng.randint(-30, 30), 1 + i) for i in range(n)]
        blocks.append((rows, f, d))
        p["blocks"].append((random_matrix(n, m), random_matrix(m, m)))
    diag = (-27381, 29818)
    answer, slope = P["additions"](blocks, diag, p)
    assert slope == 3 + 2 + 16 * 9
    for use_group in (False, True):
        alt = Counter()
        assert A["eigen"](alt, p) == slope
        for i, c in enumerate(diag):
            alt[i, i, (), ()] -= 10**30 * c
        for b, v in zip(blocks, p["blocks"]):
            A["square"](alt, b, v, use_group)
        assert alt == answer
    print(
        "pass full shifted coefficients with both direct grouping choices", len(answer)
    )


if __name__ == "__main__":
    assert __debug__
    check_lower()
    P = runpy.run_path(str(HERE / "projection.py"))
    A = runpy.run_path(str(HERE / "finite.py"))
    axis_check(P["V"])
    matrix(P, A)
    rotation_checks(P, A)
    integrated_shift(P, A)
    cpp(P, A)
    orientations(P, A)

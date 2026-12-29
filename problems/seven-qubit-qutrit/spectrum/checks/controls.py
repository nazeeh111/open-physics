"""Exact algebra and negative controls. No NumPy, optimizer or writes."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product, permutations
from pathlib import Path
import sys
import importlib.util

ROOT = Path(__file__).resolve().parents[1]


def require(condition, msg):
    if not condition:
        raise ValueError(msg)


def module(file):
    spec = importlib.util.spec_from_file_location(file.stem, file)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def spin():
    # On a Pauli of given weight count all commutation signs.
    for n, degrees, scale, constant in [(7, {0: 3, 2: 1}, 1, 3),
                                        (5, {0: 1, 1: 1}, 2, 2)]:
        mult = []
        for j in range(n+1):
            p = [1]
            for d in [-1]*j+[3]*(n-j):
                p = [x+d*y for x, y in zip(p+[0], [0]+p)]
            mult.append(scale*(1+(-1)**j)*sum(c*p[i] for i, c in degrees.items()))
        require(mult == [constant*2**n, 0, 2**n]+[0]*(n-2), "spin channel")
        print("spin identity", n, mult)


def contractions():
    # Verify the transposed-swap tests by their exact projector identities.
    for n in (2, 3, 4):
        for v in product(range(n), repeat=3):
            def act(v):
                a, b, c = v
                d = n*n-1
                w = Counter({v: d})
                for i in range(n):
                    if a == b:
                        w[i, i, c] -= n
                        w[i, c, i] += 1
                    if a == c:
                        w[i, b, i] -= n
                        w[i, i, b] += 1
                return w
            x = act(v)
            y = Counter()
            for w, t in x.items():
                row = act(w)
                require(row[v] == t, "symmetry")
                for u, z in row.items():
                    y[u] += z*t
            require(all(y[k] == (n*n-1)*x[k] for k in x.keys() | y.keys()),
                    "square of partial transpose")
        print("logical dimension", n, "all", n**3, "basis tensors")


def sparse_action(word, vector):
    flip = sum(1 << i for i, a in enumerate(word) if a in "XY")
    sign = sum(1 << i for i, a in enumerate(word) if a in "ZY")
    phase = 1j**word.count("Y")
    return {i ^ flip: c*phase*(-1)**((i & sign).bit_count()) for i, c in vector.items()}


def overlap(v, w):
    return sum(a.conjugate()*w.get(i, 0) for i, a in v.items())


def codecheck():
    # A dimension-two control, and then a dimension-three near miss.
    a = {0: 1}
    for gen in ("XZZXI", "IXZZX", "XIXZZ", "ZXIXZ"):
        shifted = sparse_action(gen, a)
        require(not shifted.keys() & a.keys(), "cosets")
        a.update(shifted)
    for columns in ([a, sparse_action("XXXXX", a)],
                    [{i: 1, 15-i: 1} for i in (0, 3, 5)]):
        k = len(columns)
        d = 16 if k == 2 else 2
        require(all(overlap(x, y) == d*(i == j) for i, x in enumerate(columns)
                    for j, y in enumerate(columns)), "orthogonal inputs")
        passed = [0, 0, 0]
        for w in product("IXYZ", repeat=7):
            h = 7-w.count("I")
            if h not in (1, 2):
                continue
            t = [sparse_action(w, x) for x in columns]
            r = overlap(columns[0], t[0])
            if all(overlap(x, y) == (i == j)*r for i, x in enumerate(columns)
                   for j, y in enumerate(t)):
                passed[h] += 1
        require(passed[1] == 21 and (passed[2] == 189) == (k == 2), "Pauli controls")
        print("dimension", k, "passed", passed[1], "+", passed[2], "of 210")


def triples():
    # Directly calculate the cubic coefficients on a non-real state.
    def determinant(a):
        return sum((-1)**sum(i > j for i, j in combinations(p, 2)) *
                   a[0][p[0]]*a[1][p[1]]*a[2][p[2]] for p in permutations(range(3)))
    for v in [{0: 1}, {0: 1, 3: 1}, {1: 1, 2: 1j, 4: -1},
              {0: 2, 1: 1+1j, 4: -2j, 5: 3-1j, 6: -1, 7: 2+1j}]:
        n = int(overlap(v, v).real)
        def mean(p):
            a = overlap(v, sparse_action(p, v))
            require(a.imag == 0 and int(a.real) == a.real, "integer expectation")
            return int(a.real)
        def pair(i, j):
            def letter(k, x, y):
                return x if k == i else y if k == j else "I"
            return [[mean([letter(k, x, y) for k in range(3)]) for y in "XYZ"]
                    for x in "XYZ"]
        a, b, c = [pair(i, (i+1) % 3) for i in range(3)]
        s = sum(mean(w)**2 for w in product("IXYZ", repeat=3) if w.count("I") == 2)
        require(sum(x*x for t in [a, b, c] for row in t for x in row) == 3*n*n,
                "pair length")
        d = -6*sum(map(determinant, (a, b, c)))
        t = 6*sum(a[i][j]*b[j][k]*c[k][i] for i, j, k in product(range(3), repeat=3))
        require(t+d == 6*n**3 and 0 <= d <= 3*n*(3*n*n-s), "cubic coefficients")
        print("triple", n, "D", Fraction(d, n**3), "T", Fraction(t, n**3))
    # Product bound by completing the square with maximum at d = 1/8.
    u = Fraction(1, 8)
    require((53+4*u)*(18-4*u/3)/243 < Fraction(393, 100), "strict gap")


def reject(description, action, token):
    try:
        action()
    except ValueError as error:
        require(token in str(error), str(error))
        print("rejected", description)
        return
    raise ValueError("false acceptance of "+description)


class Changed:
    def __init__(self, rows):
        self.rows = rows

    def __truediv__(self, name):
        return self

    def read_text(self, encoding):
        return "\n".join(self.rows)


def left_right():
    other = module(ROOT/"audit/pauli.py")
    v = module(ROOT/"checks/verify.py")
    signs = [1, 1, 1, 1, -1]
    for i in range(5):
        left = other.translate((i,))
        right = v.EXCHANGE[i]
        require(all(left.get((j,), 0) == signs[i]*signs[j]*right.get((j,), 0)
                    for j in range(5)), "orientation of exchange")
    words = (ROOT/"data/triple.txt").read_text("ascii").splitlines()
    require(all(t.split()[2].count("4") % 2 == 0
                for t in words if t.startswith("E ")), "split parity")
    print("verified both exchange conventions and all split parities")


def linear_spaces(n, k):
    # Each matrix is in reduced row echelon form. Bit 0 is the leftmost.
    for pivot in combinations(range(n), k):
        entries = [(r, j) for r, i in enumerate(pivot) for j in range(i+1, n)
                   if j not in pivot]
        for seed in range(1 << len(entries)):
            rows = [1 << j for j in pivot]
            for bit, (r, j) in enumerate(entries):
                if seed >> bit & 1:
                    rows[r] |= 1 << j
            yield rows


def supports():
    shapes = set()
    # To list the four-spaces containing 1111111, work on the six
    # coordinates of the unique subspace on which bit 6 is zero.
    for n, target in [(7, 11811), (6, 1395)]:
        count = 0
        for basis in linear_spaces(n, 3):
            count += 1
            space = [0]
            for x in basis + ([127] if n == 6 else []):
                space += [t ^ x for t in space]
            # An edge at Hamming distance two joins bits that toggle
            # together. Remove components with one-bit changes.
            free = {i for i in range(7) if (1 << i) in space}
            sizes = []
            todo = set(range(7))-free
            while todo:
                i = todo.pop()
                nbr = {j for j in todo if ((1 << i) | (1 << j)) in space}
                if nbr:
                    sizes.append(1+len(nbr))
                    todo -= nbr
            active = sum(sizes)+len(free)
            if active >= 5:
                shapes.add((tuple(sorted(sizes)), len(free), 7-active))
        require(count == target, "subspace count")
        print("binary supports", n, count)
    require(shapes == {((2, 2, 2), 1, 0), ((2, 2, 2), 0, 1),
                       ((2, 2), 1, 2), ((2, 3), 0, 2)}, "support table")
    print("recovered the four support types")


def even_strings():
    # Check every pair of distinct even three-bit words. A prescribed
    # bit value selects both sources. The flip exchanges their complements.
    even = [0, 3, 5, 6]
    for a, b in combinations(even, 2):
        m = 7 ^ a ^ b
        require(m in (1, 2, 4), "one bit in common")
        require([t for t in even if (t & m) == (a & m)] == [a, b], "sources")
        require((a ^ m, b ^ m) == (7 ^ b, 7 ^ a), "complement order")
    print("checked all six complementary transitions on an even triple")


def mutations():
    v = module(ROOT/"checks/verify.py")
    p = module(ROOT/"audit/pauli.py")
    for rank in (2, 4, 32):
        name = "triple" if rank == 32 else "rank%d" % rank
        original = (ROOT / "data" / (name+".txt")).read_text("ascii").splitlines()
        f = original[1].split()
        pos = 6 if rank == 32 else 4
        saved = int(f[pos])
        f[pos] = str(-saved)
        reject("negative multiplier "+name, lambda: v.parse_test(f, rank), "nonpositive")
        reject("negative ray "+name, lambda: p.form(f, rank, rank == 32), "positive ray")
        f[pos] = str(saved + (10**48 if rank == 32 else 1))
        damaged = [original[0], " ".join(f), *original[2:]]
        p.FOLDER = Changed(damaged)
        if rank == 32:
            reject("split multiplier", lambda: v.triple(damaged), "triple bound")
            reject("split multiplier in audit", p.split_check, "split estimate")
        else:
            reject(name+" multiplier +1", lambda: v.spectrum(rank, damaged), "residual")
            reject(name+" multiplier +1 in audit", lambda: p.spin_check(rank), "consequence")
    reject("overweight code relation",
           lambda: v.relation((0, 0, 0), (1,)*3, (0,)*4, 32), "code compression")
    reject("spin on the wrong side",
           lambda: v.relation((1, 1, 0), (0,)*3, (0, 0, 1, 1), 32), "spin compression")
    reject("mixed labels without orthogonality",
           lambda: v.relation((0, 1, 0), (0,)*7, (), 2), "mixed relation")


if __name__ == "__main__":
    spin()
    contractions()
    codecheck()
    triples()
    even_strings()
    left_right()
    supports()
    if sys.argv[1:] == ["--mutations"]:
        mutations()
    else:
        require(not sys.argv[1:], "unknown control")

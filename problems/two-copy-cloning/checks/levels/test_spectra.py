"""Small controls for the spectral comparison. No solvers required."""
from fractions import Fraction as F
import json
from pathlib import Path
from runpy import run_path
import tempfile
import unittest

CHECK = run_path(str(Path(__file__).with_name("spectra.py")))
R = range(4)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def column(a, k):
    return [x[k] for x in a]


def outer(a):
    return [[x*y for y in a] for x in a]


def table(blocks):
    return [[dot(a, b) for b in blocks] for a in blocks]


def total(G, w, s):
    z = [F()]
    def add(v, t):
        z[0] += v*t
    CHECK["statistic"](add, G, w, s, s)
    return z[0]


class SpectralTests(unittest.TestCase):
    def test_two_labels(self):
        # The three-cycle family in the two address bases.
        I = [[int(a == b) for b in R] for a in R]
        levels = [F(1)]*16+[F(1, 3)]*16
        X = [[[0]*4 for _ in R] for _ in levels]
        for i in (0, 1, 10, 11):
            X[i] = outer(I[i%4])
        X[16] = [[F(x, 2) for x in row] for row in outer([0, 0, 1, -1])]
        X[26] = [[F(x, 2) for x in row] for row in outer([1, -1, 0, 0])]
        G = table([[x] for z in X for row in z for x in row])
        for s in [F(5), F(26, 5), F(6)]:
            t = F(1, 3)
            expected = 4*(1+2*t)+64/(s-1)-s*(4+2*t*t)
            self.assertEqual(total(G, levels, s), expected)

    def test_both_bases(self):
        # A private factor of dimension two detects the transpose cost.
        H = [[F(1-2*int(i == j), 2) for j in R] for i in R]
        w = [F(1)]*16
        terms = []
        blocks = [[0]*4 for _ in range(256)]
        for b in [0, 1]:
            u = [i+1+b*(i%3-4) for i in range(8)]
            for i in range(8):
                x = [int(a == i)-F(2*u[i]*u[a], dot(u, u)) for a in range(8)]
                lab = 8*b+(3*i+1)%8
                vec = [[x[2*a+j] for j in [0, 1]] for a in R]
                for a in R:
                    for c in R:
                        blocks[16*lab+4*a+c] = [y*z for y in vec[a] for z in vec[c]]
                y = [[dot(H[a], column(vec, j)) for j in [0, 1]] for a in R] if b else vec
                terms.append((lab%4, -1 if lab&4 else 1, vec[lab%4], sum(y, [])))
        Z = [[sum(sig*v[i]*y[j] for _, sig, v, y in terms)
              for j in range(8)] for i in range(2)]
        g = sum(x*x for row in Z for x in row)
        h = sum(Z[i][2*a+j]*Z[j][2*a+i] for a in R for i in [0, 1] for j in [0, 1])
        r = sum(2*H[i][j]*f*d*dot(x, y)**2
                for i, f, _, x in terms[:8] for j, d, _, y in terms[8:])
        s = F(26, 5)
        self.assertLess(h, g)
        self.assertEqual(total(table(blocks), w, s),
                         4*r+8*(s*g+h)/(s*s-1)-16*s)

    def test_defects(self):
        for A in ([[4, 3], [3, 2]], [[0, 1], [1, 1]], [[1, 2], [1, 4]]):
            with self.assertRaises(AssertionError):
                CHECK["strict"](A)
        eye = [[int(a == b) for b in range(16)] for a in range(16)]
        with self.assertRaises(AssertionError):
            CHECK["positive"](eye, True)

    def test_wrong_price(self):
        path = Path(__file__).with_name("flat-price.json")
        doc = json.loads(path.read_text())
        doc["forms"][0][0][0] += 10**14
        with tempfile.TemporaryDirectory() as root:
            case = Path(root, "changed.json")
            case.write_text(json.dumps(doc))
            with self.assertRaises(AssertionError):
                CHECK["upper"](case)


if __name__ == "__main__":
    unittest.main(verbosity=2)

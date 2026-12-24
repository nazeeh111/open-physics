"""Exercise the constructive bound including degeneracies and explicit stop witnesses."""
import copy
from fractions import Fraction as Q
from pathlib import Path
import unittest

from algebra import mul, power
from cases import transform
from exchange_check import verify_exchange
from verify import check, read
from vandermonde import standalone

HERE = Path(__file__).resolve().parent


class Exchanges(unittest.TestCase):
    def test_degeneracies_and_cost(self):
        for p in ([1], [0, 0, 1], power([0, 0, 1], 7), power([-1, 0, 1], 6),
                  mul(power([-385, 1], 4), power([1, 0, 1], 3)),
                  [Q(1, 2**100), 0, 1],
                  mul([1, -1, 1], power([1, 5, 7], 2))):
            n = len(p)//2
            for k in (1, 2, 3, 9):
                proof, cert = standalone(p, k, 128, 32)
                a, b = verify_exchange(proof, cert, p, k)
                self.assertEqual((a, b), check(proof, p, k)["achieved_squared"])
                self.assertGreaterEqual(a, 1)
                m = (n+k-1)//k
                if n and k > 1:
                    self.assertLess(b, (400*m*m)**(2*(k-1)))

    def test_invalid_moves(self):
        p = transform("amplify", 6, 2)
        proof, cert = standalone(p, 2, 128, 36)
        self.assertEqual(cert["swaps"], 1)
        for mutate in (lambda c: c["history"].clear(),
                       lambda c: c["history"].__setitem__(0, [0, 0]),
                       lambda c: c["points"].__setitem__(1, c["points"][0]),
                       lambda c: c.update(scale=1),
                       lambda c: c["witness"]["bins"][1].pop()):
            obj = copy.deepcopy(cert)
            mutate(obj)
            with self.assertRaises(ValueError):
                verify_exchange(proof, obj, p, 2)
        x, y = cert["history"][0]
        a, b = cert["padded"]
        a[a.index(y)], b[b.index(x)] = x, y
        cert.update(history=[], swaps=0)
        with self.assertRaisesRegex(ValueError, "profitable exchange"):
            verify_exchange(proof, cert, p, 2)

    def test_expensive_start(self):
        base = HERE.parent
        name = "cheb-16-2-0.json"
        proof = read(base/"results"/name)
        x = read(base/"exchanges"/name)
        p = transform("cheb", 16, 2)
        a, b = verify_exchange(proof, x, p, 2)
        self.assertEqual(x["swaps"], 4)
        self.assertGreater(a, 1990)
        self.assertLess(b, 1991)


if __name__ == "__main__":
    unittest.main()

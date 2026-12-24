"""Exercise the complete fallback without trusting Aberth or the Newton mesh."""
from fractions import Fraction as Q
import unittest

from algebra import isolate, mul, power, scale
from cases import transform
from solve import create
from sweep import approximate
from sweep_check import audit
from verify import certify_layers


class SubdivisionTests(unittest.TestCase):
    def test_after_fast_finder_exhausted(self):
        # Two simple real locations 2^-511 apart, both of multiplicity two.
        a = Q(1, 2**1024)
        p = power(scale([Q(1, 4)-a, -1, 1], 1/(Q(9, 4)-a)), 2)
        doc, data = create(p, 2, sample=4)
        b, roots = certify_layers(p, doc["roots"])
        self.assertEqual(len(roots), 2)
        for (x, y), sign in zip(sorted(roots), [-1, 1]):
            self.assertLess(abs(x-b*(Q(1, 2)+sign*Q(1, 2**512))), 4)
            self.assertEqual(y, 0)
        proof = approximate(doc, "1/2")
        result = audit(doc, proof, p, 2, "1/2")
        self.assertEqual(result["bounds"][0], 1)
        self.assertTrue(1 <= result["bounds"][1] <= 1+Q(1, 2**33))

    def test_coincident_projections(self):
        for p in ([2], [0, 0, 1], mul(power([5, -4, 1], 3), power([-2, 1], 4)),
                  mul(power([1, 1], 2), power([-1, 1], 2)),
                  [Q(1, 2**154), 0, 1], [2**130, 0, 1],
                  mul(power([1, 1], 2), power([1+Q(1, 2**82), 1], 4)),
                  transform("cheb", 6, 2), transform("entropy", 4, 2)):
            proof = isolate(p, 18, attempts=0)
            b, roots = certify_layers(p, proof)
            self.assertGreaterEqual(b, 2**18)
            self.assertEqual(len(roots), len(p)//2)

    def test_nonpositive(self):
        for p in ([-1, 0, 1], [0, -2, 1], [4, 0, -5, 0, 1]):
            with self.assertRaisesRegex(ValueError, "odd multiplicity"):
                isolate(p, 8, attempts=0)


if __name__ == "__main__":
    unittest.main()

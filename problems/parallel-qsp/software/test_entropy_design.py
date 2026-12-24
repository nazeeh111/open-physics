"""Small-coefficient and known-spectrum tests independent of packed arithmetic."""
import copy
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from itertools import product
from math import comb
import unittest

from algebra import power
from cases import cheb
from entropy_check import check_band, low_error, positive_power, spectral, verify
from entropy_design import design
from serial import serial_chebyshev


class EntropyDesign(unittest.TestCase):
    def test_packing(self):
        for x in [[1], [0, 2, 3], [1 << 127, 3, 0, 5], list(range(31))]:
            for d in (1, 2, 4, 6):
                self.assertEqual(positive_power(x, d), power(x, d))
        for k in (2, 3):
            B = 1 << 40
            p = [B, B//4, B//7, 31, 19, 1]
            t = [3*x for x in power(p, 2*k)]
            low, a, h = low_error(t, 5, k, 3, B)
            mass = Q(0)
            for j in range(6):
                coeff = Q(comb(2*j, j), 4**j) if k == 2 else Q(1)
                coeff *= 3-sum(Q(1, 2*i+k-1) for i in range(j))
                mass += abs(coeff-Q(t[j], B**(2*k)))
            self.assertLessEqual(mass, low)
            self.assertLess(low-mass, Q(1, B))
            self.assertGreaterEqual(a, Q(comb(12, 6), 4**6) if k == 2 else 1)
            self.assertGreaterEqual(h, abs(3-sum(Q(1, 2*i+k-1) for i in range(6))))

    def test_exact_projection(self):
        for k, m, l in product((2, 3), (12, 15), (4, 8)):
            doc = design(k, 4, 2, m, l, 48)
            p, v, B = doc["taylor"], doc["response"], 1 << doc["bits"]
            lower = check_band(p, v)
            for i, a in enumerate(v):
                true = sum(p[j]*comb(2*j, j-i)*4**(m-j) for j in range(i, m+1))
                self.assertTrue(0 <= a*4**m <= lower[i] <= true)
            poly = [Q(0)]*(2*l+1)
            for j, t in enumerate(v):
                for i, u in enumerate(cheb(2*j)):
                    poly[i] += (-1)**j*Q((1+int(j > 0))*t*u, B)
            R = [4*y for y in power(poly, 2*k)]
            values = spectral(v, k, 4, B)
            self.assertEqual(R[0], values["amplitude"])
            self.assertEqual(2*R[0]-sum(R), values["signed_amplitude"])
            c, a, bounds = serial_chebyshev(R, k)
            self.assertEqual(a, values["serial_cheb_A"])
            self.assertTrue(bounds[0] <= values["serial_cheb_weighted_upper"] <= bounds[1])

    def test_unary_diagnostics(self):
        # T_2^4 is already a single word. Its unary constant is negative.
        with self.assertRaisesRegex(ValueError, "unary certificate did not prove saturation"):
            spectral([0, 1], 2, 1, 2)
        r = spectral([4, 1], 2, 1, 7)
        self.assertEqual(r["unrounded_run_ratio"], (r["signed_amplitude"]/r["amplitude"])**2)
        self.assertNotEqual(r["unrounded_run_ratio"], Q(r["signed_runs"], r["direct_runs"]))

    def test_physical_spectra(self):
        with localcontext() as ctx:
            ctx.prec = 70
            for k in (2, 3):
                doc = design(k, 4, 3, 128, 44, 56)
                cert = verify(doc, (k, 4, 3, 128, 44, 56), "1/1000")
                for rows in [[1], [1, 1], [1, 1, 1], [2, 1]]:
                    vn = score = D(0)
                    for mass in rows:
                        x = D(mass)/sum(rows)
                        vn -= x*x.ln()
                        a, b = D(1), x
                        f = D(0)
                        for i in range(2*doc["width"]+1):
                            if i % 2 == 0:
                                f += (-1)**(i//2)*(1+int(i > 0))*doc["response"][i//2]*a
                            a, b = b, 2*x*b-a
                        score += 4*x**k*(f/(1 << doc["bits"]))**(2*k)
                    self.assertLess(Q(abs(4-score-vn)), cert["trace_bias"])

    def test_corrupt(self):
        params = (2, 4, 2, 40, 14, 40)
        original = design(*params)
        verify(original, params, "1/100")
        for mutate in [lambda d: d.update(threads=3), lambda d: d.update(cutoff=4),
                       lambda d: d["response"].__setitem__(1, 1 << 45),
                       lambda d: d["taylor"].__setitem__(2, 1 << 41),
                       lambda d: d["response"].__setitem__(0, -1),
                       lambda d: d["taylor"].pop()]:
            d = copy.deepcopy(original)
            mutate(d)
            with self.assertRaises(ValueError):
                verify(d, params, "1/100")


if __name__ == "__main__":
    unittest.main()

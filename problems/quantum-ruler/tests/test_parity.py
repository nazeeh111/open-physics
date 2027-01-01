"""Controls for the gain-independent leg test and deliberately broken inputs."""
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from quantum_ruler.parity import parity_report
from quantum_ruler.spectra import read_json
from tools.experiment import plan


class ParityTests(unittest.TestCase):
    def setUp(self):
        self.data = read_json(Path('examples/relative.json'))

    def test_common_scale(self):
        original = parity_report(self.data)
        self.assertEqual(original, read_json(Path('reports/relative.json')))
        parity_report(self.data, original)
        self.assertEqual(original['status'], 'excluded')
        self.assertGreater(Q(original['contrast_lower']), Q('59.60'))
        for factor in (Q(1, 1000), Q(17, 3), Q(100000)):
            other = deepcopy(self.data)
            for obs in other['observations']:
                obs['bounds'] = [str(v * factor) for v in obs['bounds']]
            r = parity_report(other)
            self.assertEqual(r['status'], 'excluded')
            self.assertEqual(Q(r['contrast_lower']), factor * Q(original['contrast_lower']))
            with self.assertRaises(ValueError):
                parity_report(other, original)

    def test_fixed_even_total_with_destructive_interference(self):
        data = read_json(Path("examples/even-total.json"))
        # Weights on |00>, (3|10>-|01>)/sqrt(10), (|10>+3|01>)/sqrt(10), |11>.
        # An explicit separable decomposition subtracts weight 1/10 of
        # phase-averaged, unnormalized product projectors. The off-diagonal
        # cancels and all four residual diagonal entries are nonnegative.
        a,b,c,d=map(Q,("1",".01",".005",".0005"))
        q=Q(".015")
        self.assertEqual(3*(b-c)/10,q/10)
        self.assertGreater(min(a-Q(1,10),(9*b+c-q)/10,(b+9*c-q)/10,d-q*q/10),0)
        z=a+b+c+d
        odd=(a+b)*Q(16,80)/z
        seen=odd/4
        total=Q(1,4)-3*(b-c)/(20*z)
        self.assertTrue(Q(".19")<odd<Q(".21") and seen<Q(".25"))
        self.assertTrue(Q("1.1")*seen<total<Q(".275"))
        # The coherent null limits the seen mass v, never the unseen part.
        correct=parity_report(data)
        self.assertEqual(correct["status"],"unresolved")
        self.assertEqual(Q(correct['contrast_lower']),Q('.19')*Q(correct['thermal_floor'])-Q('.275'))
        parity_report(data,correct)
        wrong=dict(data,even_tail_ratio_cap=".1")
        with self.assertRaises(ValueError):
            parity_report(wrong)
        del wrong["even_total_upper"]
        self.assertEqual(parity_report(wrong)["status"],"excluded")
        with self.assertRaises(ValueError):
            parity_report(data,parity_report(wrong))

    def test_fixed_even_subtraction_bounds(self):
        d=dict(self.data,even_tail_ratio_cap=None,even_total_upper='140')
        cfg=parity_report(d)
        self.assertEqual(cfg["status"],"excluded")
        self.assertEqual(cfg['even_total_upper'],'140')
        parity_report(d,cfg)
        self.assertEqual(parity_report(dict(d,even_total_upper='1'))['status'],'inconsistent')
        for x in (-1,False,None,0.0):
            with self.assertRaises(ValueError):parity_report(dict(d,even_total_upper=x))
        with self.assertRaises(ValueError):
            parity_report(d,dict(cfg,test='adverse completion'))

    def test_unseen_even_weight(self):
        for e in (None, '2', '10'):
            self.data['even_tail_ratio_cap'] = e
            r = parity_report(self.data)
            self.assertEqual(r['status'], 'unresolved')
            parity_report(self.data, r)
            if e is None:
                self.assertIsNone(r['contrast_lower'])
        self.data['min_abs_E_meV'] = 0
        self.data['even_tail_ratio_cap'] = 0
        self.assertEqual(parity_report(self.data)['status'], 'unresolved')

    def test_falsified_certificate(self):
        proof = parity_report(self.data)
        proof['certificate']['multipliers'][1] = '0'
        with self.assertRaises(ValueError):
            parity_report(self.data, proof)
        self.data['observations'][0]['bounds'] = [-1,-1]
        r = parity_report(self.data)
        self.assertEqual(r['status'], 'inconsistent')
        self.assertIsNone(r['contrast_lower'])
        parity_report(self.data, r)

    def test_ambiguous_input(self):
        for key, value in [('temperature_upper_K', 0), ('even_tail_ratio_cap', -1),
                           ('state','static-only'), ('min_abs_E_meV', .25)]:
            with self.assertRaises(ValueError):
                parity_report({**self.data, key:value})
        for obs in self.data['observations']:
            obs['response']['odd'][0] = '-0.01'
        with self.assertRaises(ValueError):
            parity_report(self.data)
        with TemporaryDirectory() as folder:
            p = Path(folder)/'bad.json'
            for text in ('{"x": 1, "x": 2}', '{"x": NaN}', '[Infinity]', '[-Infinity]'):
                p.write_text(text)
                with self.assertRaises(ValueError):
                    read_json(p)

    def test_control_and_energy_thresholds(self):
        design = plan()
        self.assertEqual(design, read_json(Path('reports/experiment.json')))
        powers = [Q(x['common_factor_fraction_lower']) for x in design['control_power']]
        self.assertTrue(Q('.0431') < powers[0] < powers[1] < powers[2] < powers[3])
        self.assertEqual(design['moments_meV']['0'], '0.9115610')
        self.assertEqual(design['moments_meV']['32'], '0.9685595')

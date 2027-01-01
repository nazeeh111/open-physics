"""Adversarial controls for the two grids and resolved harmonics."""
from fractions import Fraction as Q
from math import cos, pi, exp
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import numpy as np
from quantum_ruler.parity import parity_report
from quantum_ruler.spectra import analyze, verify, read_json
from quantum_ruler.archive import run_archive
from quantum_ruler.catalog import C


class Grids(unittest.TestCase):
    def test_aliases(self):
        for m in (1,3,6,11):
            for d in range(-5*m,5*m+1):
                for shift in (0,.049,-.013):
                    q = np.arange(2*m)*pi/m+shift
                    contrast = np.cos(d*q[1::2]).mean()-np.cos(d*q[0::2]).mean()
                    expect = -2*cos(shift*d) if d%(2*m)==m else 0
                    self.assertAlmostEqual(contrast,expect)

    def test_model_at_six(self):
        data = read_json(Path("examples/comb.json"))
        cert = parity_report(data)
        self.assertEqual(cert,read_json(Path('reports/comb.json')))
        self.assertEqual(cert['span_lower'],6)
        self.assertGreater(Q(cert['contrast_lower']),40)
        parity_report(data,cert)
        # A projector onto the complement of the ground singlet has 15
        # excited states. The inelastic weight is ground moment times R.
        x = exp(-.5/(.08617333262*.3))
        r = (1+x)/(1+15*x)
        for jitter in (0,.005,.01,-.01):
            c = cos(6*jitter*pi)
            odd,even=(.25+13/294*c)*r,(.25-13/294*c)*r
            for value,obs in zip([950*odd+50*even,50*odd+950*even],data['observations']):
                self.assertTrue(obs['bounds'][0] < value < obs['bounds'][1])
        self.assertTrue(15*x*12/4 < .09*.20)
        data['period']=0
        with self.assertRaises(ValueError):
            parity_report(data)
        data['period']=6
        data['even_tail_ratio_cap']=None
        self.assertIsNone(parity_report(data)['span_lower'])

    def test_harmonic(self):
        # Dimer covering in a ring of length 8 with distance 4. The weights
        # are 0.5 at odd grid points and 0 at even ones in the singlet limit.
        # The lower limit leaves room for missing weight. The oriented
        # periodic average counts the same partner in either direction.
        data=read_json(Path('examples/contrast.json'))
        data.update(geometry='chain',distances=[2,4],components='axis',cells=[],observations=[])
        for i in (1,3,5,7):
            q=str(Q(i,4))
            data['cells'].append(dict(id=q,channel='chain',q_pi=[q,q],min_abs_E_meV='0.48'))
        data['cells'].append(dict(id='u',channel='chain',q_pi=[0,2],min_abs_E_meV=0,unseen=True))
        data['observations']=[dict(id='resolved',bounds=['.20','.25'],
               response={c['id']:([0,0] if c['id']=='u' else [1,1]) for c in data['cells']})]
        r=analyze(data)
        self.assertTrue(verify(data,r))
        self.assertEqual(r['offsets']['2']['common_factor_fraction_lower'],'0')
        self.assertGreater(Q(r['offsets']['4']['negative_lower']),Q('.14999'))
        self.assertGreater(Q(r['offsets']['4']['common_factor_fraction_lower']),Q('.5999'))
        for c in data['cells']:
            c['q_pi']=[0,2]
        self.assertEqual(analyze(data)['status'],'unresolved')

    def test_new_information(self):
        # Rotating the second leg of the existing control by pi about x
        # interchanges its even and odd z channels. The positive sign can
        # then give information missed by the original difference score.
        data=read_json(Path('examples/contrast.json'))
        data['components']='axis'
        for row in data["observations"]:
            row['response']['o'],row['response']['e']=row['response']['e'],row['response']['o']
        r=analyze(data)
        self.assertEqual(r['status'],'excluded')
        rung=r['offsets']['0']
        self.assertLess(Q(rung['filtered_lower']),Q(1,2))
        self.assertGreater(Q(rung['positive_lower']),Q('.05'))


class Archive(unittest.TestCase):
    @unittest.skipUnless(Path('.cache/copper/CopperNitrate_SdotS.dat').exists(),
                         "download the pinned tables for the live replay")
    def test_originals_and_warm_bound(self):
        folder=Path('.cache/copper')
        report=run_archive(folder,C)
        self.assertEqual(report['points'],68)
        self.assertEqual(report['negative_bins'],24)
        self.assertAlmostEqual(report['qfi_tutorial'],2.3445047)
        self.assertEqual(report['rows'][4]['forced_fraction'],.071666)
        u=report['warm_pair']
        self.assertEqual(u['if_equivalent_and_rotation_invariant'],'separable')
        val,change=Q(u['upper_negative_dot']),Q(u['relative_increase_to_threshold'])
        self.assertLess(val,Q('.247014'))
        self.assertEqual(val*(1+change),Q(1,4))
        self.assertLess(Q('.012'),change)
        self.assertLess(change,Q('.0121'))
        with TemporaryDirectory() as tmp:
            name='CopperNitrate_SdotS.dat'
            (Path(tmp)/name).write_bytes((folder/name).read_bytes()+b' ')
            with self.assertRaisesRegex(ValueError,'differs from the pinned bytes'):
                run_archive(Path(tmp),C)

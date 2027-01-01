"""Checks of the calibration logic and independent four-dimer calculations."""
from fractions import Fraction as Q
from math import exp,log
import json
from pathlib import Path
from unittest import TestCase,skipUnless

import numpy as np

from quantum_ruler import bridges as br, copper_series as cs
from quantum_ruler.contracts import analyze_input,verify_input
from tools import heat_bounds as hb
from tests.test_hot_legs import _place

ROOT=Path(__file__).resolve().parents[1]
ARCHIVE=ROOT/".cache"/"copper"
SOURCE=ARCHIVE/cs.CAPS["series"]
NOTEBOOK=ARCHIVE/cs.CAPS["notebook"]
DATA=json.loads((ROOT/"examples/series.json").read_text())


class Calibration(TestCase):
    @skipUnless(NOTEBOOK.is_file(),"fetch with --only notebook for exact replay")
    def test_notebook(self):
        raw=NOTEBOOK.read_bytes()
        self.assertEqual(cs.check_notebook(raw)["zero_based_cell"],3)
        self.assertRaises(ValueError,cs.check_notebook,raw+b" ")
        cell="".join(json.loads(raw)["cells"][3]["source"])
        self.assertIn("Cr = 2*(2*np.abs(Gzz) - np.abs(1/4 + Gzz))",cell)
        self.assertIn("tau2 = Cr**2",cell)
        self.assertNotIn("maximum(",cell)

    def test_clipping(self):
        for low,high in map(lambda r:tuple(map(Q,r)),DATA["reported_magnitudes"]):
            y=(high+low)/2
            s=cs.transcription(y,(high-low)/4,Q(2))
            self.assertEqual(Q(s["uncapped_expression"]),2*y-Q(1,2))
            if high<.25:
                self.assertGreater(Q(s["square_without_clipping"][0]),Q(".005464"))
                self.assertEqual(Q(s["corrected_at_fixed_scale"][1]),0)
            else:
                self.assertEqual(s["corrected_pair_square"],s["square_without_clipping"])
        for v in (Q("-.01"),Q(".76")):
            self.assertRaises(ValueError,cs.transcription,v,Q(0),Q(1))

    def test_reference_only_is_nonempty(self):
        # Independent warm dimers with no external contacts. At lower
        # temperatures choose independent Werner pairs with the indicated
        # raw central value times the common physical scale.
        r=analyze_input(DATA)
        verify_input(DATA,r)
        self.assertEqual(r["status"],"reference pairs separable")
        self.assertEqual(r["rows"][0]["fraction_entangled_then_separable_lower"],"0.3520023099")
        self.assertEqual(r["reference_scale_lower"],"0.593640498336")
        scale=Q(".8")
        self.assertLessEqual(Q(r["reference_scale_lower"]),scale)
        self.assertLessEqual(scale,Q(r["reference_scale_upper"]))
        for i,row in enumerate(r["rows"]):
            a,b=map(Q,DATA["reported_magnitudes"][i])
            if i==6:
                t=sum(map(Q,DATA["temperature_windows_K"][i]))/2
                y=Q(1/(1+3*exp(-.442/(.0861733*float(t))))-.25)
                self.assertTrue(a<y/scale<b)
                self.assertLess(y,Q(".25"))
            else:
                y=scale*(a+b)/2
            self.assertTrue(0<=y<=Q(".75"))
            lo,hi=map(Q,row["magnitude"])
            self.assertTrue(lo<=y<=hi)
            self.assertLessEqual(Q(row["mean_concurrence_lower"]),max(Q(0),2*y-Q(".5")))

    def test_sampling_weights_and_matrix_norms(self):
        rows=[tuple(map(Q,q)) for q in DATA["reported_magnitudes"]]
        y=sum(rows[0])/2
        # One of 100 distinct bonds may carry almost all the signal.
        w=2*(Q(".8")*y-Q(".25"))
        self.assertGreater(w,Q(".67"))
        self.assertEqual(w*Q(".75")+(1-w)*Q(".25"),Q(".8")*y)
        self.assertIn("sampling weight",analyze_input(DATA)["fraction_unit"])
        # Shared spin C coupled to S_A+S_B, with contact Hamiltonian
        # norm .162 per link, but matrix norm .216. Misreading the
        # matrix budget would falsely force a fraction above .4.
        theta=7.05*.0861733
        p=exp(.440/theta)/(exp(.440/theta)+exp(.216/theta)+2*exp(-.108/theta))
        self.assertLess(p,.5)
        self.assertTrue(float(rows[6][0])<(p-.25)/.625<float(rows[6][1]))
        self.assertTrue(rows[0][0]<(Q(".4")*Q(".75")+Q(".6")*Q(".25"))/Q(".625")<rows[0][1])

    def test_contract(self):
        r=analyze_input(DATA)
        self.assertRaises(ValueError,verify_input,DATA,None)
        self.assertRaises(ValueError,verify_input,DATA,{**r,"status":"open"})
        for change in [dict(reference_index=0),dict(reference_index=True),
                       dict(relative_scale_allowance="1"),dict(temperature_windows_K=[]),
                       dict(mode="shared"),dict(reported_magnitudes=[["0","1"]]*7)]:
            self.assertRaises(ValueError,analyze_input,dict(DATA,**change))
        far=dict(DATA,reported_magnitudes=[["1/2","3/4"]]*6+[[".01",".03"]])
        bad=analyze_input(far)
        self.assertEqual(bad["status"],"inconsistent")
        self.assertEqual(bad["rows"],[])
        self.assertEqual(analyze_input(dict(DATA,relative_scale_allowance=".1"))
                         ["rows"][0]["fraction_entangled_then_separable_lower"],"0.2668020789")
        no=analyze_input(dict(DATA,reference_budget_meV="2.5"))
        self.assertEqual(no["status"],"reference separability open")
        self.assertEqual(Q(no["rows"][0]["fraction_entangled_then_separable_lower"]),0)

    @skipUnless(SOURCE.is_file(),"fetch the copper archive to check against original table")
    def test_originals_and_endpoint_conflict(self):
        self.assertEqual(cs.example(ARCHIVE),DATA)
        result=cs.study(ARCHIVE)
        _,_,y,e=cs.table(ARCHIVE)
        for name,p in result["results"].items():
            twice,three=p["audit"]
            self.assertEqual(twice["status"],"incompatible")
            self.assertEqual(three["status"],"open")
            cold=Q(twice["cold"]["magnitude_floor"])
            warm=Q(twice["warm_magnitude_ceiling"])
            ratio=cold*(y[-1]-2*e[-1])/(warm*(y[0]+2*e[0]))
            self.assertAlmostEqual(float(ratio),float(twice["scale_ratio_lower"]),10)
            at=Q(twice["minimum_error_multiplier_for_overlap"])
            self.assertTrue(2<at<3)
            self.assertEqual(cs.endpoint_audit(ARCHIVE,name,at-Q(".00001"))["status"],"incompatible")
            self.assertEqual(cs.endpoint_audit(ARCHIVE,name,at+Q(".00001"))["status"],"open")
            for ref in p["reference_only"]:
                self.assertEqual(ref["status"],"reference pairs separable")
                self.assertGreater(Q(ref["rows"][0]["fraction_entangled_then_separable_lower"]),0)


class Blocks(TestCase):
    def test_trace_moments_and_free_energies(self):
        # Direct spin matrices in the whole 2^8 basis. This check uses
        # neither magnetization reduction nor the partition tail estimate.
        d=np.array([[1,0,0,0],[0,-1,2,0],[0,2,-1,0],[0,0,0,1]],float)/4
        strong=sum(_place(np.eye(4)*.75+d,[i,i+1],8) for i in range(0,8,2))
        weak=sum(_place(d,[i,i+1],8) for i in range(1,7,2))
        for name,case in cs.CAPS["profiles"].items():
            j=Q(case["block_triplet_meV"])
            k=Q(4,3)*br._weights(br.TABLE["scenarios"][name])[3]
            cost=Q(case["block_cost_meV"])
            t=Q(cs.CAPS["maximum_cold_K"])
            theta=float(t*hb.KB_UP)
            H=float(j)*strong+float(k)*weak
            eig=np.linalg.eigvalsh(H)
            F=-theta*log(sum(np.exp(-eig/theta)))/4
            self.assertGreater(F,-float(cost))
            self.assertLess(F,-float(cost)+.000003)
            moments=np.array([0]*7,dtype=object)
            for spin in range(9):
                rows,factor=hb._block(8,spin,j,k)
                moments+=np.array(hb._moments(rows,6),dtype=object)
            for n,value in enumerate(moments):
                self.assertAlmostEqual(float(Q(value,factor**n)),
                       sum((float(4*j+3*k/4)-eig)**n),9)
            self.assertRaises(ValueError,hb.trace_check,j,k,cost,t,15)

    def test_monotone_weak_bonds(self):
        d=np.array([[1,0,0,0],[0,-1,2,0],[0,2,-1,0],[0,0,0,1]],float)/4
        rng=np.random.default_rng(8157)
        terms=[_place(d,[i,i+1],6) for i in range(5)]
        for _ in range(12):
            H=sum(q*d for q,d in zip(rng.uniform(0,1,5),terms))
            val,u=np.linalg.eigh(H)
            state=(u*np.exp(-val))@u.T
            for link in terms:
                self.assertLess(np.trace(link@state),0.)

"""Independent checks of signed pulse integration, trial dispersion and targets."""
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
from unittest import TestCase
import json

import numpy as np

from quantum_ruler import sweep as s, geometry as g
from quantum_ruler.catalog import D


def example():
    return json.loads(Path("examples/sweep.json").read_text())


class Pulse(TestCase):
    def test_printed_and_design(self):
        archive=s.study(D)
        self.assertEqual(archive["measured_work"],"unavailable")
        self.assertEqual(archive["exchange_field_T"]["esr_g"],["28.4830340","30.8939636"])
        self.assertEqual(archive["design"][4]["targets"]["1"]["centroid_T_above"]["esr_g"],"19.3221028")
        d=example()
        report=s.sweep_report(d)
        self.assertEqual([r["rectangle_columns"] for r in report["results"][:4]],[10,9,1,0])
        self.assertEqual(report["results"][0]["rung_fraction_lower"],"0.64025257")
        self.assertEqual(report["results"][-1]["test"],"unresolved")
        for b in d["bins"]:
            del b["positive_mean_T"]
        self.assertEqual(s.sweep_report(d)["results"][0]["test"],"unresolved")

    def test_signed_extrema_and_missing_bins(self):
        bins=[dict(field_T=[0,1],positive=[3,5],negative=[0,2]),
              dict(field_T=[1,3],positive=[4,5],negative=[1,3]),
              dict(field_T=[3,8],positive=[1,4],negative=[0,2])]
        rows,H=s.read_bins(bins,False)
        for target in [0,1,3,8]:
            lo,hi=s.centroid(rows,target)
            extremes=[]
            for mass in product(*[(l,h) for b,x,y,l,h in rows]):
                for fields in product(*[(a,b) if i>=target else (0,) for i,a,b,l,h in rows]):
                    extremes.append(Q(sum(v*x for v,x in zip(mass,fields)),sum(mass)))
            self.assertEqual((lo,hi),(min(extremes),max(extremes)))
        with self.assertRaises(ValueError):
            s.read_bins(bins,True)
        bins[0]["negative"]=[0,3]
        with self.assertRaises(ValueError):
            s.read_bins(bins,False)
        with self.assertRaises(ValueError):
            s.read_bins(bins[1:],False)
        with self.assertRaises(ValueError):
            s.read_bins(bins[::2],False)

    def test_large_gain_and_input_guards(self):
        d=example()
        old=s.sweep_report(d)
        for row in d["bins"]:
            row["positive"]=[str(Q(x)*12345678901) for x in row["positive"]]
        self.assertEqual(s.sweep_report(d)["results"],old["results"])
        with self.assertRaises(ValueError):
            s.sweep_report(d,old)
        for k,v in [("exchange_field_upper_T",20),("temperature_cap_K",0.1),
                    ("periodic_columns",None),("periodic_columns",15),
                    ("mode","pulse"),("polarization_change_lower",1),
                    ("target_fields_T",[1]),("target_fields_T",[3,3]),
                    ("target_fields_T",[]),("refine_exchange_field",1)]:
            with self.subTest(key=k,value=v),self.assertRaises(ValueError):
                s.sweep_report({**d,k:v})
        d["bins"][0]["positive_mean_T"]=[0,4]
        with self.assertRaises(ValueError):
            s.sweep_report(d)

    def test_sweep_directions(self):
        d=example()
        d["mode"]="bath-down"
        with self.assertRaises(ValueError):
            s.sweep_report(d)
        d["polarization_change_lower"]="0.998"
        d["path_T"]=d.pop("target_fields_T")
        d["target_steps"]=list(range(len(d["path_T"])))
        def reverse():
            d["path_T"].reverse()
            d["bins"].reverse()
            for row in d["bins"]:
                row["positive"],row["negative"]=row["negative"],row["positive"]
                for k,v in list(row.items()):
                    if "_mean" in k:
                        new=("positive" if k.startswith("negative") else "negative")+"_mean_T"
                        row[new]=row.pop(k)
        with self.assertRaises(ValueError):
            s.sweep_report(d)
        reverse()
        a=s.sweep_report(d)
        self.assertEqual(a["results"][-1]["test"],"excluded")
        d["mode"]="bounded-heat-down"
        with self.assertRaises(ValueError):
            s.sweep_report(d)
        d.update(temperature_cap_K=0,periodic_columns=16)
        down=s.sweep_report(d)
        d["mode"]="bounded-heat-up"
        reverse()
        up=s.sweep_report(d)
        for a,b in zip(up["results"],reversed(down["results"]),strict=True):
            self.assertEqual(a.pop("step")+b.pop("step"),11)
            self.assertEqual(a,b)
        d["polarization_change_lower"]=".95"
        self.assertEqual(s.sweep_report(d)["results"][0]["test"],"unresolved")
        d["bins"][0]["negative"]=[1,2]
        self.assertEqual(s.sweep_report(d)["results"][0]["test"],"unresolved")

    def test_field_recrossing(self):
        d=json.loads(Path("examples/pulse.json").read_text())
        report=s.sweep_report(d)
        self.assertEqual([r["field_T"] for r in report["results"]],["20"]*3)
        self.assertEqual([Q(r["truncated_moment_T"][0]) for r in report["results"]],
                         [Q(-43,188),Q(-3781,188),Q(0)])
        self.assertEqual([r["test"] for r in report["results"]],["unresolved"]*3)
        # Incorrectly sorting only by B would select +89 at 21 T.
        self.assertEqual(s.from_work(Q(".94")*89*21/94/30,Q(0))["test"],"excluded")
        for k,v in [("path_T",[0,40]),("target_steps",[1,True]),("target_steps",[1,7]),
                    ("target_fields_T",[20])]:
            with self.assertRaises(ValueError):
                s.sweep_report({**d,k:v})

    def test_inconsistent_polarization_span(self):
        d=json.loads(Path("examples/pulse.json").read_text())
        d.update(path_T=[0,10,20,40],target_steps=[2],polarization_change_lower=1,
            bins=[dict(field_T=[0,10],positive=[300,300],negative=[0,0]),
                  dict(field_T=[10,20],positive=[0,0],negative=[289,289]),
                  dict(field_T=[20,40],positive=[89,89],negative=[0,0])])
        with self.assertRaisesRegex(ValueError,"span above two"):
            s.sweep_report(d)
        d["bins"][1]["negative"]=[230,289]
        self.assertEqual(s.sweep_report(d)["results"][0]["step"],2)

    def test_within_segment_mean_span(self):
        d=json.loads(Path("examples/pulse.json").read_text())
        d.update(path_T=[0,20,40],target_steps=[1],polarization_change_lower=1,
            bins=[dict(field_T=[0,20],positive=[300,300],negative=[289,289],
                       positive_mean_T=[1,1],negative_mean_T=[19,19]),
                  dict(field_T=[20,40],positive=[89,89],negative=[0,0])])
        with self.assertRaisesRegex(ValueError,"span above two"):
            s.sweep_report(d)
        d["bins"][0].pop("positive_mean_T")
        self.assertEqual(s.sweep_report(d)["results"][0]["field_T"],"20")

    def test_threshold_inversion(self):
        for t,e,d,r in [(Q(0),Q(0),Q(0),True),(Q(".48"),Q(".002"),Q(0),False),
                        (Q("1.5"),Q(".0045"),Q(".026"),False),
                        (Q(".3"),Q(".0045"),Q(".026"),True)]:
            for h in (1,2,9,10,32):
                xi,b,z=s.threshold(t,e,h,dm=d,dynamic=r)
                self.assertLess(s.from_work(xi,t,e,dm=d,dynamic=r)["rectangle_columns"],h)
                self.assertGreaterEqual(s.from_work(xi+Q(1,10**10),t,e,dm=d,
                                                     dynamic=r)["rectangle_columns"],h)
        with self.assertRaises(ValueError):
            s.from_work(Q(".8"),Q(".48"))
        for h in [0,-4,True]:
            with self.assertRaises(ValueError):
                s.threshold(Q(0),columns=h)

    def test_plateau_refinement(self):
        d=example()
        d.update(refine_exchange_field=True,exchange_field_upper_T=31,debit_meV_per_spin=0)
        r=s.sweep_report(d)
        c=r["field_calibration"]
        self.assertEqual(c["active"]["field_T"],"30")
        self.assertTrue(Q("30.4378")<Q(c["upper_T"])<Q("30.438"))
        self.assertEqual(r["results"][0]["test"],"excluded")
        d.update(refine_exchange_field=False)
        self.assertEqual(s.sweep_report(d)["results"][0]["test"],"unresolved")
        d.update(refine_exchange_field=True,collinear_dm_cap_meV=".026",debit_meV_per_spin=".002")
        self.assertEqual(s.sweep_report(d)["field_calibration"]["upper_T"],"31")
        for k,v in [("periodic_columns",32),("exchange_field_upper_T",40)]:
            with self.assertRaises(ValueError):
                s.sweep_report({**d,k:v})

    def test_band_formula(self):
        # Three mobile singlet rungs, odd filling for the periodic determinant.
        # Apply every microscopic exchange before taking the expectation.
        N,m,r=6,3,.59
        rho=m/N
        P=np.array([1.,0.,0.,0.])
        S=np.array([0.,1.,-1.,0.])/np.sqrt(2)
        ks=np.pi+2*np.pi*np.arange(-1,2)/N
        state=np.zeros(4**N,complex)
        for occupied in combinations(range(N),m):
            amp=np.linalg.det(np.exp(1j*np.outer(occupied,ks))/np.sqrt(N))
            v=np.array([amp])
            for i in range(N):
                v=np.kron(v,S if i in occupied else P)
            state+=v
        self.assertAlmostEqual(np.linalg.norm(state),1)
        def dot(i,j):
            v=state.reshape([2]*(2*N)).swapaxes(i,j).ravel()
            return .5*np.vdot(state,v).real-.25
        leg=sum(dot(2*i+a,(2*i+2+a)%(2*N)) for i in range(N) for a in (0,1))
        rung=sum(dot(2*i,2*i+1) for i in range(N))
        t=np.sum(-np.cos(ks))/N
        expect=(2+r)/8-(2+r)*rho/2+(rho-t+(rho**2-t*t)/2)/2
        self.assertAlmostEqual((leg+r*rung)/(2*N),expect)
        for density,cost in s._densities():
            x=2*float(density)
            t=np.sin(np.pi*x)/np.pi
            self.assertLessEqual((x-t+(x*x-t*t)/2)/2,float(cost))

    def test_work_identity_and_entropy(self):
        # Exact isolated dimer, neither full polarization nor low temperature
        # at the top field. Check each field against finite-temperature F.
        E=np.array([-.75,.25,.25,.25])
        m=np.array([0,-1,0,1])
        kT=.43
        grid=np.linspace(0,1.32,16385)
        truth=np.exp(-(E-grid[:,None]*m)/kT)
        F=-kT*np.log(truth.sum(axis=1))/2
        P=(truth@m)/truth.sum(axis=1)
        self.assertLess(P[-1],.9)
        for i in [0,2345,8172,16111]:
            work=(np.diff(P[i:])@((grid[i:-1]+grid[i+1:])/2))
            value=F[i]+grid[i]*P[i]/2
            upper=.125-(work+grid[-1]*(1-P[-1]))/2
            self.assertAlmostEqual(upper-value,.125-grid[-1]/2-F[-1],8)
            self.assertGreaterEqual(.125-work/(2*P[-1]),upper)

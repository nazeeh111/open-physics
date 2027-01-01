"""Independent quantum calculations for the four-nucleus discrimination task."""
from copy import deepcopy
import json
from fractions import Fraction as Q
from math import atan, cos, log, pi, sin, sqrt
from pathlib import Path
import unittest

import numpy as np

from quantum_ruler import gradient as g, isotope as iso
from quantum_ruler.contracts import analyze_input, verify_input


def product(arrays):
    out=np.ones((1,1),complex)
    for v in arrays:
        out=np.kron(out,v)
    return out


def readout():
    total=np.zeros((32,32),complex)
    for k in range(5):
        angle=(k+.5)*pi/5
        axis=np.array([[0,np.exp(-1j*angle)],[np.exp(1j*angle),0]])
        total+=(-1)**k*product([axis]*5)/5
    return total


def state(x):
    # Hard instance, mixed between the two relative signs.
    rho=np.zeros((32,32),complex)
    rho[0,0]=rho[-1,-1]=.5
    rho[0,-1]=rho[-1,0]=x-.5
    return rho


def move(rho,h,b,angles,offsets):
    flip=np.array([[0,1],[1,0]])
    xx=product([np.eye(2),*(flip if sign<0 else np.eye(2) for sign in h)])
    u=product([np.eye(2),*(np.diag(np.exp(np.array([-1j,1j])*(offset+b*y*z)/2))
                             for y,z,offset in zip(h,angles,offsets,strict=True))])
    v=xx@u@xx
    return v@rho@v.conj().T


def score(rho,h,angles,offsets):
    delta=move(rho,h,1,angles,offsets)-move(rho,h,-1,angles,offsets)
    return .5+np.trace(readout()@delta).real/4,.5+np.abs(np.linalg.eigvalsh(delta)).sum()/4


class Gradient(unittest.TestCase):
    def test_independent_readout(self):
        ideal=np.zeros((32,32),complex)
        ideal[0,-1]=-1j
        ideal[-1,0]=1j
        np.testing.assert_allclose(readout(),ideal,atol=3e-15)
        self.assertEqual(g.LABELS,tuple("".join("+" if i>0 else "-" for i in row)
                                        for row in iso.PATTERNS))

    def test_overlapping_and_product_strategies(self):
        x=iso.fidelity(5)
        self.assertEqual(x,Q("0.782"))
        for angle in [0,.01,.29,.5,.78]:
            r=g.contrast(x,Q(str(angle)))
            for h in iso.PATTERNS:
                a=[angle/2]*4
                p,hopt=score(state(float(x)),h,a,[0]*4)
                self.assertAlmostEqual(p,hopt,13)
                self.assertAlmostEqual(p,float(r["success_floor"]),10)
                # Equatorial input with an idle |0> electron.
                separable=product([np.diag([1,0])]+[np.ones((2,2))/2]*4)
                s=score(separable,h,a,[.14,-.21,.17,.023])[1]
                self.assertAlmostEqual(s,float(r["product_cap"]),10)
                # A tensor product of two GHZ blocks saturates the
                # biseparable ceiling under the trusted analyzer.
                first=np.array([1,0,0,1])/sqrt(2)
                second=np.array([1,0,0,0,0,0,0,1])/sqrt(2)
                vector=np.kron(first,second)
                b=score(np.outer(vector,vector),h,a,[0]*4)[0]
                self.assertAlmostEqual(b,float(r["biseparable_parity_cap"]),10)

    def test_adverse_complex_state_and_calibration(self):
        x=Q(".782")
        phase,err,offset,loss=map(Q,(".29",".002",".004",".001"))
        r=g.contrast(x,phase,err,offset,loss)
        # A pure phase-shifted GHZ state attains the lower visibility.
        c=float(2*x-1)
        rho=state(float(x))
        rho[0,-1]+=1j*sqrt(1-c*c)/2
        rho[-1,0]=rho[0,-1].conjugate()
        for h in iso.PATTERNS:
            p,_=score(rho,h,[float(phase-err)/2]*4,[-float(offset),0,0,0])
            self.assertAlmostEqual(p-float(loss),float(r["success_floor"]),10)
        self.assertTrue(r["advantage"])
        self.assertFalse(g.contrast(x,phase,Q(".01"),Q(".02"),Q(".01"))["advantage"])
        self.assertEqual(Q(g.contrast(x,phase,offset=Q("1.5"))["success_floor"]),Q(1,2))
        self.assertEqual(Q(g.contrast(Q(".45"))["success_floor"]),Q(1,2))

    def test_ideal_optimum(self):
        self.assertFalse(g.optimum(Q(3,4))["advantage"])
        for x in [Q(".751"),Q(".782"),Q(".8"),Q(".98"),Q(1)]:
            row=g.optimum(x)
            u0,u1=map(Q,row["tan_half_phase"])
            def sign(u):
                t=u**2
                return (2*x-1)**2*(1-6*t+t*t)**2*((1+t)**3+(1+t)**2+1+t+1)-1
            self.assertGreaterEqual(sign(u0),0)
            self.assertLessEqual(sign(u1),0)
            def f(t):
                return (float(2*x-1)*sin(2*t)-sqrt(1-cos(t/2)**8))/2
            t=2*atan(float(u0+u1)/2)
            p=f(t)
            self.assertAlmostEqual(p,float(row["gain"][0]),11)
            self.assertAlmostEqual(p,float(row["gain"][1]),11)
            self.assertGreaterEqual(p+1e-12,max(f(pi*j/4000) for j in range(1001)))

    def test_budget_and_decision(self):
        data=json.loads(Path(__file__).resolve().parents[1].joinpath("examples/challenge.json").read_text())
        report=analyze_input(data)
        verify_input(data,report)
        self.assertTrue(report["all_beat_product"])
        self.assertTrue(report["all_exclude_biseparable_if_parity"])
        self.assertEqual(report["results"]["++--"]["wins_to_clear_both"],194182)
        args=list(map(Q,(".29",".002",".004",".001",".782")))
        budget=g.sample_plan(*args)
        self.assertEqual(budget["shots_total"],413100)
        target=g.contrast(args[4],*args[:4])
        margin=float(target["success_floor"])-max(float(target[k]) for k in ("product_cap","biseparable_parity_cap"))
        self.assertLess(sum(sqrt(log(3/r)/(2*budget["shots_each"])) for r in (.01,.04)),margin)
        self.assertIsNone(g.sample_plan(*args[:4],Q(".75"))["shots_each"])
        for n,want in ((193881,False),(193882,True)):
            out=g.infer(n,300000,Q(".01"),args[0],args[1],args[3])
            self.assertEqual(out["beats_separable"],want)
        for key,value in (("phase_rad",.29),("phase_rad","-.29"),("readout_bias","1.1"),
                          ("family_risk","0"),("pattern_order",["++--"]*3)):
            self.assertRaises(ValueError,analyze_input,{**data,key:value})
        bad=deepcopy(data)
        bad["records"][1]["correct"]=True
        self.assertRaises(ValueError,analyze_input,bad)
        self.assertRaises(ValueError,verify_input,data,None)
        self.assertRaises(ValueError,verify_input,data,{**report,"all_beat_product":1})

    def test_idle_channel_and_phase_program(self):
        for j,signs in enumerate(iso.PATTERNS):
            for k in range(5):
                run=g.setting(g.LABELS[j],k)
                self.assertEqual(run["flip_before_and_after"],[a for a,b in zip(("C5","C2","C6","14N"),signs) if b<0])
                self.assertEqual(Q(run["equatorial_angle_in_pi"]),Q(2*k+1,10))
                self.assertEqual(g.guess(k,[1,-1,1,-1,-1]),-(-1)**k)
        self.assertRaises(ValueError,g.guess,3,[1,1,-1,0,1])
        self.assertRaises(ValueError,g.setting,"++++",1)
        self.assertRaises(ValueError,g.setting,"++--",5)
        args=list(map(Q,(".29",".002",".004",".001",".782")))
        cap=Q(".001")
        coarse=g.contrast(args[-1],*args[:4])
        fine=g.contrast(args[-1],*args[:4],channel=cap)
        self.assertEqual(Q(coarse["success_floor"])-Q(fine["success_floor"]),cap)
        self.assertEqual(Q(fine["product_cap"])-Q(coarse["product_cap"]),cap)
        self.assertEqual(g.sample_plan(*args,channel=cap)["shots_each"],235299)
        self.assertIsNone(g.sample_plan(*args,channel=Q(".005"))["shots_each"])
        self.assertEqual(Q(g.contrast(args[-1],*args[:4],channel=Q(1))["product_cap"]),1)
        self.assertRaises(ValueError,g.contrast,args[-1],*args[:4],channel=Q(-1))

    def test_tail_allocation_and_accessible_counts(self):
        z=Q(0)
        v=g.sample_plan(Q(".29"),z,z,z,Q(1),miss=Q("1e-8"))
        self.assertEqual(v["shots_each"],2329)
        self.assertEqual(Q(v["decision_risk"]),Q("5e-9"))
        self.assertEqual(Q(v["decision_risk"])+Q(v["low_score_risk"]),Q("1e-8"))
        u=g.sample_plan(Q(".04"),z,z,z,Q(".752"))
        self.assertEqual(u["shots_each"],468932902)
        self.assertIsNone(g.infer(66,100,Q(".01"),Q(".001"),z,z)["wins_to_clear_both"])
        self.assertRaises(ValueError,g.infer,67,100,Q(".01"),Q(".001"),z,z)
        def check(wins):
            return g.infer(wins,300000,Q(".01"),Q(".29"),Q(".002"),Q(".001"),channel=Q(".001"))
        self.assertFalse(check(194181)["beats_separable"])
        self.assertTrue(check(194182)["beats_separable"])
        self.assertEqual(check(194182)["most_wins_clearing_both"],234229)
        self.assertTrue(check(234229)["excludes_biseparable_with_parity"])
        self.assertRaises(ValueError,check,234230)
        self.assertEqual(g.contrast(Q(".40"))["strategy"],"independent guess")
        self.assertEqual(g.contrast(Q(".782"),offset=Q("1.50"))["strategy"],"independent guess")
        self.assertEqual(Q(g.contrast(Q(".40"),loss=Q(".01"))["success_floor"]),Q(".49"))

    def test_sign_record_is_necessary(self):
        v=state(.782)
        h=iso.PATTERNS[0]
        def means(angle):
            vals=[np.trace(readout()@move(v,h,s,[angle/2]*4,[0]*4)).real for s in [1,-1]]
            return sum(vals)/2,(vals[0]-vals[1])/2
        for t in (.1,.2,.5):
            raw,labelled=means(t)
            self.assertAlmostEqual(raw,0,14)
            self.assertAlmostEqual(labelled,.564*sin(2*t),14)
        self.assertAlmostEqual((means(1e-6)[1]/1e-6)**2,1.272384,10)

    def test_unclipped_mixture_and_conflict(self):
        # At phase 0.75, the upper pure-state expression plus bias
        # exceeds one. Clipping before dividing would overstate the weight.
        row=g.infer(900000,1000000,Q(".01"),Q(".75"),Q(0),Q(".04"))
        actual=(.9-sqrt(log(300)/2000000)-.5-.04-sin(1.5)/4)/(sin(1.5)/4)
        self.assertAlmostEqual(actual,float(row["genuine_weight_lower_with_parity"]),9)
        self.assertRaises(ValueError,g.infer,999,1000,Q(".01"),Q(".10"),Q(0),Q(0))
        for bad in (Q(-1),Q("0.786"),Q(1)):
            self.assertRaises(ValueError,g.contrast,Q(".78"),bad)
        for k in range(31):
            q=Q(k,20)
            for cosine,f in [(False,sin),(True,cos)]:
                a,b=g._trig(q,cosine)
                self.assertLess(b-a,Q("2e-19"))
                self.assertAlmostEqual(float(a),f(float(q)),14)

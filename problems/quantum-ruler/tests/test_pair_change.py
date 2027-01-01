"""Sharpness, calibration corners and adversarial warm pairs."""
from fractions import Fraction as Q
from itertools import product
import json
from math import sqrt
from pathlib import Path
from unittest import TestCase

import numpy as np

from quantum_ruler import pair_change as pc
from quantum_ruler.contracts import analyze_input,verify_input
from tests.test_pair_heat import P,PAULI,concurrence
from tests.test_hot_legs import _partial_transpose as pt


ROOT=Path(__file__).resolve().parents[1]
SPEC=json.loads((ROOT/"examples/pair-change.json").read_text())
TENSOR=json.loads((ROOT/"examples/tensor.json").read_text())
ROWS=[tuple(map(Q,r)) for r in SPEC["reported_magnitudes"]]
Z=Q(0)
A=Q(1,2)


def werner(y):
    return (.25+y)*P+(.75-y)*(np.eye(4)-P)/3


def rotate(y,target):
    u=(target-(.75-y)/3)/((.25+y)-(.75-y)/3)
    v=np.kron(np.diag([sqrt(u)+1j*sqrt(1-u),sqrt(u)-1j*sqrt(1-u)]),np.eye(2))
    return v@werner(y)@v.conj().T


def statistic(a,b,x):
    y=np.trace(P@(x*a+(1-x)*b)).real-.25
    noniso=x*np.trace(a@a).real+(1-x)*np.trace(b@b).real-.25-4*y*y/3
    return y,noniso


class PairChange(TestCase):
    def test_attaining_sequences(self):
        for i in range(1,11):
            for j in range(11):
                x,y=i/10,j/40
                # At y=1/4 the first branch has quadratic, not linear,
                # excess. Resolve it above roundoff in the matrix test.
                tiny=1e-6 if j==10 and i<10 else 1e-8
                if x<4*y:
                    a=werner(.25+tiny)
                    b=werner((y-x*(.25+tiny))/(1-x))
                else:
                    a=rotate(.25+tiny,.25+y/x)
                    b=np.eye(4)/4
                self.assertLess(np.linalg.eigvalsh(pt(a,1))[0],0)
                self.assertGreaterEqual(np.linalg.eigvalsh(pt(b,1))[0],-1e-12)
                v,s=statistic(a,b,x)
                self.assertAlmostEqual(v,y,12)
                need=pc.required_spread(Q(i,10),Q(j,40))
                X,Y,E=Q(i,10),Q(j,40),Q(str(tiny))
                if X<4*Y:
                    exact=Q(4,3)*X/(1-X)*(Q(".25")+E-Y)**2
                else:
                    exact=Q(4,3)*(X*(Q(".25")+E)**2-Y**2)
                self.assertGreater(exact,need)
                self.assertAlmostEqual(s,float(exact),12)
                self.assertGreater(s,float(need))
                self.assertLess(s-float(need),1e-7)
                self.assertGreaterEqual(float(pc.possible_warm(Q(j,40),Q(s))),x-1e-10)

    def test_identical_tensors_and_zero_bulk_moment_do_not_force_loss(self):
        scale=Q(3,4)/max(lo for lo,hi in ROWS)
        y=scale*ROWS[-1][1]
        t=Q(1,4)-y/3
        self.assertGreater(t,Q(1,10))
        self.assertLess(t*t-Q(1,100)-(2*y/3)**2,0)
        base=werner(float(y))
        move=np.diag([.1,0,0,-.1])
        states=(base+move,base-move)
        np.testing.assert_allclose(sum(states)/2,base,atol=1e-15)
        self.assertAlmostEqual(concurrence(base),0.,12)
        for rho in states:
            self.assertGreater(min(np.linalg.eigvalsh(rho)),0)
            self.assertGreater(concurrence(rho),0)
            self.assertAlmostEqual(np.trace(P@rho).real-.25,float(y),12)
            for a,b in product(PAULI,repeat=2):
                self.assertAlmostEqual(np.trace((rho-base)@np.kron(a,b)),0,12)

    def test_warm_singlet_scalar_does_not_locate_entanglement(self):
        # Identical singlet probability on every bond, all pairs separable
        # in one sample and all entangled in the other. No one-site moments.
        for y in (0.,.01,.12,.248):
            a,b=werner(y),rotate(.251,.25+y)
            self.assertAlmostEqual(np.trace(a@P),np.trace(b@P),12)
            self.assertAlmostEqual(concurrence(a),0.,12)
            self.assertGreater(concurrence(b),.0019)
            for s in PAULI:
                self.assertAlmostEqual(np.trace(b@np.kron(s,np.eye(2))),0.,12)

    def test_polynomial(self):
        rng=np.random.default_rng(204197)
        for _ in range(600):
            a,b,c,d=[Q(int(k)) for k in rng.integers(-10,11,size=4)]
            l,u=sorted([Q(int(k),4) for k in rng.integers(-8,9,size=2)])
            pts=[float(l),float(u)]
            roots=np.roots([3*float(a),2*float(b),float(c)])
            pts.extend(t.real for t in roots if t.imag==0 and float(l)<=t.real<=float(u))
            expected=min(np.polyval([float(w) for w in (a,b,c,d)],t) for t in pts)
            self.assertEqual(pc._positive_polynomial(a,b,c,d,l,u),expected>=-1e-12)
        # Touch a repeated irrational-free stationary point and cross it
        # by an amount a double precision optimizer would be unable to see.
        for eps in [Z,Q(1,10**40),Q(-1,10**40)]:
            # (x-1)^2 (x+1)
            self.assertEqual(pc._positive_polynomial(Q(1),Q(-1),Q(-1),1+eps,Z,Q(2)),eps>=0)

    def test_gain_and_precision(self):
        a=analyze_input(SPEC)
        verify_input(SPEC,a)
        self.assertEqual(a["infimum"],["0.2420213181","0.2420213182"])
        self.assertEqual(a["relative_only_boundary"],["0.0745919397","0.0745919398"])
        self.assertEqual(a["absolute_only_boundary"],["0.0212756200","0.0212756201"])
        self.assertEqual(pc.threshold(ROWS,A,uniform=True)[0],"0.0444860395")
        # Jointly solving the same-gain constraints beats subtracting
        # separately optimized cold and warm weight bounds.
        self.assertGreater(Q(a["warm_fraction_supremum"]),Q(a["cold_fraction_floor"]))
        self.assertEqual(pc.sensitivity(ROWS,Z,Z,Z)["status"],"no loss compatible")
        self.assertEqual(pc.sensitivity(ROWS,A,Z,Z,Q(".013"))["status"],"no loss compatible")
        self.assertEqual(pc.sensitivity(ROWS,A,Q(".01"),Z)["infimum"][0],"0.0806760671")
        for uniform in (False,True):
            for rel in (False,True):
                for drift in (Z,Q(".005"),Q(".01")):
                    l,h=map(Q,pc.threshold(ROWS,A,drift,relative=rel,uniform=uniform))
                    for q,required in [(l-Q("1e-9"),True),(h+Q("1e-9"),False)]:
                        out=pc.sensitivity(ROWS,A,Z if rel else q,q if rel else Z,drift,uniform)
                        self.assertEqual(out["status"]=="change required",required)

    def test_strict_vs_positive_infimum(self):
        # Fix gain at one by the first and middle points. Fraction 3/4
        # at cold, warm y=3/16. Required B is exactly 1/64.
        rows=[(Q(5,8),)*2,(Q(3,4),)*2,(Q(3,16),)*2]
        out=pc.sensitivity(rows,Q(5,8),Q(1,8),Z)
        self.assertEqual(out["status"],"change required")
        self.assertEqual(Q(out["infimum"][1]),Q("1e-10"))
        self.assertEqual(pc.sensitivity(rows,Q(5,8),Q(1,8)+Q("1e-30"),Z)["status"],
                         "no loss compatible")
        rows[-1]=(Q(1,4),)*2
        self.assertEqual(pc.sensitivity(rows,Q(5,8),Z,Z)["status"],"change required")
        self.assertEqual(pc.sensitivity(rows,Q(5,8),Z,Q("1e-50"))["status"],"no loss compatible")
        rows[-1]=(Q(1,4)+Q("1e-30"),)*2
        self.assertEqual(pc.sensitivity(rows,Q(5,8),Z,Z)["status"],"no loss compatible")

    def test_general_gain_sweep(self):
        # Direct fine gain grids with a separate expression for the inverse
        # purity curve, including the linear branch and simultaneous budgets.
        rng=np.random.default_rng(2199)
        for _ in range(52):
            c,w,h,ra,rr=[int(k) for k in rng.integers(1,100,size=5)]
            floor=Q(c+130,400)
            rows=[(Q(2,3),Q(3,4)),(Q(h+200,350),Q(1)),(Q(w,600),Q(w,400))]
            absq=Q(ra,2000)
            relq=Q(rr,400)
            out=pc.sensitivity(rows,floor,absq,relq,Q(".01"))
            gains=np.linspace(float(floor/rows[0][1]),float(Q(3,4)/max(r[0] for r in rows)),6001)
            m=np.minimum(.75,1.01*gains*float(rows[-1][1]))
            u=float(absq**2)+4*float(relq**2)*m**2/3
            e=np.where(m>=.25,1,np.where(u<=(m-4*m**2)/3,
                       u/(u+(4/3)*(.25-m)**2),np.minimum(1,16*m**2+12*u)))
            est=max(0.,np.min(2*np.maximum(float(floor),2*gains/3)-.5-e))
            lower,upper=map(float,out["infimum"])
            self.assertLessEqual(lower,est+1e-11)
            self.assertLessEqual(est-upper,3e-4)

    def test_same_entangled_subset(self):
        d=pc._alternative(ROWS)
        f=Q(d["common_entangled_fraction"])
        s=Q(d["gain"])
        for i,kind in ((0,"cold"),(-1,"warm")):
            a,b=map(Q,d[kind+"_magnitudes"])
            x=(f*a+(1-f)*b)/s
            self.assertTrue(ROWS[i][0]<=x<=ROWS[i][1])
            self.assertGreater(concurrence(werner(float(a))),0)
            self.assertLess(concurrence(werner(float(b))),1e-12)
        for m,(l,u) in zip(d["middle_magnitudes"],ROWS[1:-1],strict=True):
            self.assertTrue(l<=Q(m)/s<=u)
        self.assertLess(Q(d["warm_excess_purity"]),Q(".0213")**2)

    def test_separate_decrease(self):
        a=pc.decrease(ROWS,A)
        self.assertEqual(a["strict_decrease_weight_floor"],"0.082465277777")
        s=Q(a["limiting_gain"])
        self.assertEqual(s*ROWS[0][0],A)
        self.assertEqual(Q(a["exact_mean_infimum"]),Q(".5")-(Q(".25")+s*ROWS[-1][1]))
        self.assertEqual(pc.decrease(ROWS,A,Q(".05"),Q(".10"))["strict_decrease_weight_floor"],
                         "0.015711805555")
        self.assertEqual(pc.decrease(ROWS,A,Q(".1"))["status"],"no decrease compatible")
        self.assertEqual(pc.decrease(ROWS,Z)["status"],"no decrease compatible")

    def test_tensor_ratio(self):
        t=analyze_input(TENSOR)
        verify_input(TENSOR,t)
        self.assertEqual(Q(t["resolved_relative_squared_upper"]),Q(171,10**6))
        self.assertLess(Q(t["relative_rms"]),Q(".02"))
        result=analyze_input(dict(SPEC,relative_rms=t["relative_rms"]))
        self.assertGreater(Q(result["infimum"][0]),Q(".3247"))
        # Every tensor vertex for one class. The maximizing corner uses
        # both signs for uncertain cross terms.
        box=[(Q(-8-i),Q(-4-i)) if i%4==0 else (Q(-i),Q(10-i)) for i in range(9)]
        best=max(3*sum(q*q for q in v)/sum(v[::4])**2-1 for v in product(*box))
        self.assertEqual(best,pc.tensor_ratio([(Q(1),box)]))
        self.assertEqual(best,pc.tensor_ratio([(Q(1),[(a/31,b/31) for a,b in box])]))
        self.assertRaises(ValueError,pc.tensor_ratio,[(Q(1),[(Z,Z)]*9)])

    def test_contract(self):
        for spec in (TENSOR,SPEC):
            self.assertRaises(ValueError,verify_input,spec,None)
            self.assertRaises(ValueError,verify_input,spec,{**analyze_input(spec),"extra":True})
            self.assertRaises(ValueError,analyze_input,{**spec,"other":1})
        for changes in (dict(absolute_rms="-.01"),dict(identical_warm_pairs=1),dict(cold_anchor=".8"),
                        dict(warm_gain_drift="1"),dict(temperature_windows_K=[])):
            self.assertRaises(ValueError,analyze_input,dict(SPEC,**changes))
        self.assertRaises(ValueError,analyze_input,dict(TENSOR,classes=[]))
        self.assertRaises(ValueError,analyze_input,dict(TENSOR,unresolved_relative_rms="-1"))
        out=pc.sensitivity([(Q(".1"),)*2,(Q(".2"),)*2],A,Z,Z)
        self.assertEqual(out["status"],"inconsistent")
        self.assertIsNone(out["infimum"])

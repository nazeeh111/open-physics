"""Interacting excited-state tests of the occupation and pair bounds."""
from fractions import Fraction as Q
from math import log,sqrt
from pathlib import Path
from unittest import TestCase
import json

import numpy as np

from quantum_ruler import levels as lv
from quantum_ruler.contracts import analyze_input,verify_input
from tests.test_entropy_paths import S,jcond,reduce_to,unit,L,D
from tests.test_pair_heat import KB,hermitian,P
from tests.test_hot_legs import _exp_hermitian as eh,_partial_transpose as pt

ROOT=Path(__file__).resolve().parents[1]
CASE=json.loads((ROOT/"examples/levels.json").read_text())


class Doublets(TestCase):
    def test_projection(self):
        rng=np.random.default_rng(384571)
        for n in (2,3):
            for _ in range(28):
                v=rng.normal(size=(4**n,3))+1j*rng.normal(size=(4**n,3))
                state=unit(v@v.conj().T)
                p=np.mean([np.trace(reduce_to(state,[i],n,4)[2:,2:]).real for i in range(n)])
                h=-p*log(p)-(1-p)*log(1-p)
                q=0.
                avg=np.zeros((4,4),complex)
                for i in range(n-1):
                    pair=reduce_to(state,[i,i+1],n,4)
                    g=pair[np.ix_([0,1,4,5],[0,1,4,5])]
                    avg+=g
                    q+=np.trace(g).real*(L-jcond(unit(g)))
                self.assertLessEqual(S(state)+q,n*(L+h)+1e-12)
                self.assertLessEqual(avg.trace().real*(L-jcond(unit(avg))),q+1e-12)
        # Correlated flags. Conditionally entangled when both sites are in
        # their target doublets. Dropping the occupancy weight is unsound.
        rho=np.eye(16)/16
        ids=[0,1,4,5]
        rho[np.ix_(ids,ids)]=(.501*P+.499*(np.eye(4)-P)/3).real/4
        self.assertLess(np.linalg.eigvalsh(pt(rho[np.ix_(ids,ids)],1))[0],0.)
        self.assertGreater(S(rho),2*(L+L)-D)
        self.assertLess(S(rho),2*(L+L)-D/4)

    def test_mixing(self):
        rng=np.random.default_rng(14573)
        checked=0
        for d in (2,3,4):
            for m in (1,3):
                for _ in range(12):
                    # Every block acts on the exterior as well as the ion.
                    a=hermitian(rng,m)
                    g=2*m
                    q=g*(d-1)
                    b=hermitian(rng,g)
                    e=hermitian(rng,q)
                    x=rng.normal(size=(g,q))+1j*rng.normal(size=(g,q))
                    x*=.69/np.linalg.norm(x,ord=2)
                    lo=np.kron(np.eye(2),a)+b/np.linalg.norm(b,ord=2)
                    hi=16.8*np.eye(q)+np.kron(np.eye(2*d-2),a)+e/np.linalg.norm(e,ord=2)
                    H=np.block([[lo,x],[x.conj().T,hi]])
                    for t in (9,15,20):
                        beta=1/(KB*t)
                        s=eh(-beta*H)
                        p=(s[g:,g:].trace()/s.trace()).real
                        z=(eh(-beta*hi).trace()/s.trace()).real
                        self.assertLessEqual(p*np.exp(-beta*.69*sqrt((1-p)/p)),z+1e-11)
                        self.assertLessEqual(z,(d-1)*np.exp(-beta*14.8)+1e-11)
                        if lv.mixing(Q(t),Q(".01"),d,Q("16.8"),Q(2),Q(".69"))["sufficient"]:
                            checked+=1
                            self.assertLess(p,.01)
        self.assertGreater(checked,100)

    def test_entropy_alone_can_hide_singlets(self):
        def h(p):
            return (-p*log(p/3)-(1-p)*log(1-p))*float(lv.R)
        self.assertLess(h(.19102),5.8)
        self.assertGreater(h(.19104),5.8)
        mixed=.5*P+np.eye(4)/8
        self.assertAlmostEqual(min(np.linalg.eigvalsh(pt(mixed,1))),-.125,14)

    def test_gap_is_not_population(self):
        # Keep the measured excitation fixed. A rotation between nominal
        # crystal-field doublets can leave 50% on the upper label.
        u=1/sqrt(2)*np.array([[1.,1.],[-1.,1.]])
        H=np.kron(u@np.diag([0,17.1])@u.T,np.eye(2))
        rho=unit(eh(-H/(15*KB)))
        self.assertAlmostEqual(np.trace(rho[2:,2:]),.50,12)
        self.assertAlmostEqual(np.ptp(np.linalg.eigvalsh(H)),17.1,12)

    def test_report(self):
        out=analyze_input(CASE)
        verify_input(CASE,out)
        self.assertEqual(out["status"],"displacement-averaged projected pair separable")
        self.assertEqual(out["mixing"]["margin_lower_meV"],"0.462321675688")
        self.assertEqual(out["required_entropy_J_per_mol_K_upper"],"5.148070993373")
        self.assertEqual(out["debit_boundary_lower_J_per_mol_K"],"0.651929006627")
        self.assertEqual(out["entangled_edge_fraction_upper"],"0.872964906916")
        self.assertEqual(analyze_input(dict(CASE,translation_equivalent=True))
                         ["status"],"every projected pair separable")
        for debit,tag in ((".65","displacement-averaged projected pair separable"),(".652","open")):
            self.assertEqual(analyze_input(dict(CASE,debit_J_per_mol_K=debit))["status"],tag)
        fail=analyze_input(dict(CASE,mixing=dict(CASE["mixing"],off_diagonal_norm_upper_meV=".8")))
        self.assertEqual(fail["status"],"open")
        self.assertNotIn("entangled_edge_fraction_upper",fail)
        self.assertRaises(ValueError,verify_input,CASE,None)
        self.assertRaises(ValueError,verify_input,CASE,dict(out,mixing=None))
        for change in [dict(levels=1),dict(levels=True),dict(translation_equivalent=1),
                       dict(debit_J_per_mol_K="-.1"),dict(higher_level_probability_upper=".5"),
                       dict(mixing={}),dict(kind="certified"),dict(temperature_K=-1)]:
            self.assertRaises(ValueError,analyze_input,dict(CASE,**change))

    def test_entropy_capacity_overlap(self):
        d=dict(CASE,reported_J_per_mol_K="6.32011269365633",debit_J_per_mol_K="0",
               translation_equivalent=True)
        d.pop("mixing")
        self.assertEqual(analyze_input(d)["status"],"open")
        self.assertNotIn("entangled_edge_fraction_upper",analyze_input(d))

    def test_ledger(self):
        bar=lv.study()
        self.assertIn("RbYbSe₂",bar["inputs"]["materials"])
        zero=bar["rows"][0]["checks"][0]
        self.assertEqual(zero["status"],"inconsistent")
        self.assertEqual(zero["minimum_debit_J_per_mol_K"],"0.036853678356")
        for row in bar["rows"]:
            p=float(Q(row["p"]))
            if not p:
                continue
            classical=-(1-p)*log(1-p)-p*log(p/3)
            for case in row["checks"]:
                self.assertAlmostEqual(float(case["label_entropy_upper_J_per_mol_K"]),
                                       float(lv.R)*classical,11)

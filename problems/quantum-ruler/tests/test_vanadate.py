"""Thermodynamic, spatial and matrix checks of the crossed-chain example."""
from fractions import Fraction as Q
import json
from math import log,sqrt
from pathlib import Path
from unittest import TestCase

import numpy as np

from quantum_ruler.contracts import analyze_input,verify_input
from quantum_ruler import vanadate as v
from tests.test_hot_legs import _place,_exp_hermitian
from tests.test_pair_heat import SS,PAULI
from tests.test_entropy_paths import S,L,reduce_to,unit
from tools.chain_bounds import power,traces,pressure

ROOT=Path(__file__).resolve().parents[1]
CASE=json.loads((ROOT/"examples/vanadate.json").read_text())
AUDIT=json.loads((ROOT/"examples/heat-audit.json").read_text())


def d(n,i):
    return _place(SS.real,[i,(i+1)%n],n)


def H(n,ring=False):
    return sum(d(n,i) for i in range(n-1+ring))


class Vanadate(TestCase):
    def test_contract(self):
        for spec in (CASE,AUDIT):
            report=analyze_input(spec)
            verify_input(spec,report)
            self.assertRaises(ValueError,verify_input,spec,None)
            self.assertRaises(ValueError,verify_input,spec,dict(report,status="certified"))
            self.assertRaises(ValueError,analyze_input,dict(spec,other=0))
        for change in [dict(chain_fraction_lower="0"),dict(cold_debit_K_per_chain_spin="-1"),
                       dict(warm_temperature_K=".1"),dict(time_reversal_of_triple_mean=1)]:
            self.assertRaises(ValueError,analyze_input,dict(CASE,**change))
        self.assertRaises(ValueError,analyze_input,dict(AUDIT,integration_start_K=0))
        self.assertEqual(analyze_input(dict(CASE,downward_allowance_J_per_mol_K="0"))["status"],"inconsistent")
        trusted=analyze_input(CASE)
        self.assertEqual(trusted["status"],"aligned triple changes")
        self.assertEqual(trusted["cold"]["aligned_genuine_weight_lower"],"0.053809395291")
        self.assertEqual(trusted["pair_loss_fraction_lower"],"0.210074472353")
        self.assertEqual(trusted["mean_concurrence_decrease_lower"],"0.292986125973")
        self.assertEqual(trusted["warm"]["triple_deficit_upper"],"0.069560335016")
        no_tr=analyze_input(dict(CASE,time_reversal_of_triple_mean=False))
        self.assertEqual(no_tr["status"],"pair loss required")
        self.assertIsNone(no_tr["warm"]["genuine_triple_cost_lower"])
        self.assertEqual(trusted["cold"]["physical_genuine_triple_fraction_lower"],"0.053809395291")
        self.assertAlmostEqual(float(trusted["minimum_capacity_safe_debit"]),.066853678356,11)
        for b,deduction,state in [(".2",".25","pair loss required"),(".08",".29","pair loss required"),
                                    (".08",".5","mean decreases"),(".8","1.0","open")]:
            self.assertEqual(analyze_input(dict(CASE,cold_debit_K_per_chain_spin=b,
                 downward_allowance_J_per_mol_K=deduction))["status"],state)

    def test_pressure_and_open_chain_invariants(self):
        e6=np.linalg.eigvalsh(H(6))
        e8=np.linalg.eigvalsh(H(8))
        ring=np.linalg.eigvalsh(H(8,True))
        self.assertGreater((e6[0]-e8[0])/2,float(v.CAP["trial_gain"]))
        self.assertLess(-ring[0]/8,float(v.CAP["bulk_gain_ceiling"]))
        block=np.linalg.eigvalsh(H(4))
        def exact(e,t,n):
            return log(sum(np.exp(-e*t)))/n
        data=traces(4,(Q(1),)*3)
        for beta,w in v.CAP["ring_pressures"].items():
            a=Q(beta)
            self.assertLess(exact(ring,float(a),8),float(w))
            low,high=pressure(data,a)
            self.assertAlmostEqual(float(low),exact(block,float(a),4),12)
            self.assertAlmostEqual(float(high),exact(block,float(a),4),12)
        self.assertGreater(exact(block,.275,4),.698690)
        self.assertLess(exact(ring,.4125,8),.710022)
        # Test entropy secant against exact derivative on the periodic cell.
        weights=np.exp(-.275*ring)
        s=exact(ring,.275,8)+.275*np.average(ring,weights=weights)/8
        self.assertGreater(s,3*.698690-2*.710022)

    def test_spatial_edges(self):
        coeff=tuple(map(Q,v.CAP["center_weights"]))
        g=-sum(float(w)*(d(6,i)+np.eye(64)/4) for i,w in enumerate(coeff))
        peak=np.linalg.eigvalsh(g)[-1]
        self.assertLess(peak,.43)
        self.assertAlmostEqual(peak,.42986491626435,11)
        self.assertLessEqual(peak,float(power(6,coeff,1100)[1]-sum(coeff)/2)+1e-12)
        rng=np.random.default_rng(10937)
        for n in range(6,19):
            for _ in range(50):
                a=rng.uniform(-.5,.5,size=n)
                active=a>0
                b=sum(float(w)*np.roll(a,i-2) for i,w in enumerate(coeff))
                self.assertLessEqual(a.sum(),b[active].sum()+1e-12)

    def test_three_site_witness(self):
        h=H(3)
        self.assertAlmostEqual(min(np.linalg.eigvalsh(h)),-1.,12)
        rng=np.random.default_rng(3817)
        for i in (0,1,2):
            for _ in range(8):
                q=rng.normal(size=2)+1j*rng.normal(size=2)
                q/=np.linalg.norm(q)
                hq=_place(np.outer(q,q.conj()),[i],3)@h
                e=np.linalg.eigvalsh(reduce_to(hq,[j for j in range(3) if j!=i],3))[0]
                self.assertAlmostEqual(-e,.5 if i==1 else (1+sqrt(5))/4,12)

    def test_biseparable_ball(self):
        # Explicitly find a product across one cut for every random
        # witness. Its time-reversed mixture has the same score.
        rng=np.random.default_rng(56891)
        pauli=[np.kron(a,b) for a in PAULI for b in PAULI]
        edges=[(0,1),(0,2),(1,2)]
        ops=np.array([_place(q,k,3) for k in edges for q in pauli])
        theta=np.kron(PAULI[1],np.kron(PAULI[1],PAULI[1]))
        for _ in range(65):
            w=rng.normal(size=27)
            w/=np.linalg.norm(w)
            a=np.tensordot(w,ops,axes=1)
            other=edges[np.argmax(np.sum(w.reshape(3,9)**2,axis=1))]
            i=3-sum(other)
            options=[]
            for m in PAULI:
                block=reduce_to(_place((m+np.eye(2))/2,[i],3)@a,other,3)
                self.assertAlmostEqual(block.trace(),0.,12)
                options.append(max(np.linalg.eigvalsh(block)))
            self.assertGreaterEqual(max(options),sqrt(5/27))
            rho=unit(_exp_hermitian(a*.5))
            np.testing.assert_allclose(theta@rho.conj()@theta,rho,atol=1e-12)
            p=np.linalg.eigvalsh(rho)
            np.testing.assert_allclose(p[::2],p[1::2],atol=1e-12)
            z=np.einsum("ijk,kj->i",ops,rho).real
            self.assertAlmostEqual(z@z,8*np.trace(rho@rho).real-1,12)
            if z@z>=5/27:
                self.assertGreaterEqual(3*L-S(rho),float(v._price(Q(5,27))))

    def test_entropy_radius(self):
        q=5/27
        vals=[]
        for k in [1,2,3]:
            x=(k+sqrt(k*(4-k)*q))/4
            p=[x/k]*k+[(1-x)/(4-k)]*(4-k)
            self.assertAlmostEqual(4*sum(a*a for a in p)-1,q)
            vals.append(sum(a*log(4*a) for a in p))
        self.assertAlmostEqual(min(vals),float(v._price(Q(5,27))),12)
        self.assertAlmostEqual(min(vals),.082029766246,11)

    def test_audit(self):
        a=analyze_input(AUDIT)
        self.assertEqual(a["status"],"incompatible")
        self.assertEqual(a["entropy_increment_upper_J_per_mol_K"],"5.411494519501")
        for alternative in (dict(integration_start_K=".4"),dict(heat_capacity_over_R_upper=".40")):
            self.assertEqual(analyze_input(dict(AUDIT,**alternative))["status"],"open")
        # A finite set of piecewise constant heat capacities, including
        # the exact maximizing rectangular curve.
        cap=Q(".35")
        end=Q(a["latest_filled_temperature_K"])
        self.assertAlmostEqual(float(cap*v.R)*log(float(end)/2),5.411494519501,10)
        rng=np.random.default_rng(69491)
        for _ in range(25):
            curve=rng.uniform(0,.35,18)
            curve*=min(1,3.79473/sum(curve))
            val=curve@np.log(np.arange(3,21)/np.arange(2,20))
            self.assertLessEqual(val*float(v.R),5.411494519501)

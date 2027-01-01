"""Check optimal sensors, all seven cuts, and every local readout branch."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import atan, cos, log, sqrt
from pathlib import Path
import json
import unittest
import numpy as np

from quantum_ruler import blind as b
from quantum_ruler.contracts import analyze_input,verify_input
from quantum_ruler.isotope import PATTERNS

Z=np.array(list(product([1,-1],repeat=4)))
DICKE=(Z.sum(axis=1)==0).astype(float)/sqrt(6)


def ideal_phases(t):
    return np.exp(-1j*(np.array(PATTERNS)@Z.T)*atan(float(t))/2)


def helstrom(state,phases):
    vecs=phases*state
    # The overlap is between the two opposite signs.
    amps=(vecs**2 @ np.ones(16)) if not np.iscomplexobj(state) else phases**2@abs(state)**2
    return (1+np.sqrt(np.maximum(0,1-np.abs(amps)**2)))/2


def local_effects(pattern,t):
    c=cos(2*atan(float(t)))
    m={k:np.zeros((16,16),complex) for k in (-1,1)}
    for x,y,z,w in product([-1,1],repeat=4):
        r=b.analyzer(pattern,x,y,z,t)
        labels=(r["first_X"],r["second_Y"],r["third_Y"],r["last"])
        assert len(set(labels))==4 and list(labels[2:])==r["rotate_both"]
        assert r["diagonal_first_element"]==f"({x} + ({y})i)/sqrt(2)"
        assert r["diagonal_second_element"]=="1"
        a,v,h=r["final_axis_unnormalized"]
        assert v=="-sqrt(2)" and h=="0"
        axis=(float(Q(a))-1j*sqrt(2))/sqrt(2+c*c)
        turn=np.diag([(x+1j*y)/sqrt(2),1])
        # Pull projectors back to the original order and basis.
        vectors=[np.array([1,x]),np.array([1,1j*y]),
                 turn.conj().T@np.array([1,1j*z]),turn.conj().T@np.array([1,w*axis])]
        psi=1.
        for name in b.ORDER:
            psi=np.kron(psi,vectors[labels.index(name)]/sqrt(2))
        m[w]+=np.outer(psi,psi.conj())
    return m


class Hidden(unittest.TestCase):
    def test_exact_optimal_inputs(self):
        for t in (Q(1,40),b.DEFAULT,Q(1,2),Q("0.57735")):
            ph=ideal_phases(t)
            claimed=b.ceilings(t)
            probes={"all_probes_cap":DICKE,"product_cap":np.ones(16)/4,
                    "biseparable_cap":(np.abs(Z[:,1:].sum(axis=1))==1).astype(float)/sqrt(12)}
            for k,v in probes.items():
                np.testing.assert_allclose(helstrom(v,ph),float(claimed[k]),atol=2e-12,rtol=0)
                for item in ph:
                    p=item*v
                    q=item.conj()*v
                    op=np.outer(p,p.conj())-np.outer(q,q.conj())
                    score=.5+np.sum(np.abs(np.linalg.eigvalsh(op)))/4
                    self.assertAlmostEqual(score,float(claimed[k]),11)

    def test_physical_readout(self):
        for t in (Q(1,32),b.DEFAULT,Q(1,2),Q(4,7)):
            q=float(b.ceilings(t)["dicke_success_floor"])
            for p,ph in zip(b.LABELS,ideal_phases(t),strict=True):
                m=local_effects(p,t)
                np.testing.assert_allclose(m[1]+m[-1],np.eye(16),atol=2e-15)
                rho_plus=np.outer(ph*DICKE,ph.conj()*DICKE)
                for sign,rho in [(1,rho_plus),(-1,rho_plus.conj())]:
                    self.assertAlmostEqual((m[sign]@rho).trace().real,q,11)
                vals,vectors=np.linalg.eigh(rho_plus-rho_plus.conjugate())
                for k,sgn in [(0,-1),(-1,1)]:
                    np.testing.assert_allclose(m[sgn]@vectors[:,k],vectors[:,k],atol=2e-13)
                # Every diagonal state is sign independent on average.
                for j in range(16):
                    self.assertAlmostEqual((m[1][j,j]+m[-1][j,j]).real/2,.5,13)

    def test_classical_side_information(self):
        # Random signs on individual qubits erase the reduced-state
        # coherence. Knowing the signs suffices to restore it at readout.
        mean=np.zeros((16,16))
        phase=ideal_phases(b.DEFAULT)
        for r in product((0,1),repeat=4):
            mask=Z[:,np.array(r,dtype=bool)].prod(axis=1)
            inp=mask*DICKE
            mean+=np.outer(inp,inp)/16
            np.testing.assert_allclose(phase*inp*mask,phase*DICKE,atol=1e-15)
        np.testing.assert_allclose(mean,np.diag(DICKE**2),atol=1e-15)
        for h in phase:
            plus,minus=np.diag(h),np.diag(h.conj())
            np.testing.assert_allclose(plus@mean@minus,minus@mean@plus,atol=1e-15)

    def test_boundary_and_dropout(self):
        t=Q("0.57735026918962576450911")
        r=b.infer(1000,1000,Q(".01"),Q("0.0190020389857806766181"),t)
        self.assertEqual(r["status"],"inconsistent")
        self.assertIsNone(r["two_up_population_lower"])
        self.assertIsNone(r["joined_weight_lower"])
        r=b.infer(49,50,Q(".01"),Q(0))
        self.assertIsNone(r["wins_to_exclude_biseparable"])
        self.assertEqual(r["wins_inconsistent_from"],50)
        self.assertEqual(b.infer(50,50,Q(".01"),Q(0))["status"],"inconsistent")
        d=b.plan(visibility=Q(0),channel=Q(0),loss=Q(".01"))
        self.assertEqual(Q(d["design_success_floor"]),Q(".49"))
        self.assertEqual(Q(b.plan(loss=Q(1))["design_success_floor"]),0)
        # At any returned boundary the stated status must actually occur.
        for t in [Q(1,10000),b.DEFAULT,Q(4,7),t]:
            for n in (50,100,5000,400000):
                r=b.infer(0,n,Q(".01"),Q(0),t)
                for k,expected in (("wins_to_exclude_biseparable","four joined"),
                                   ("wins_inconsistent_from","inconsistent")):
                    j=r[k]
                    if j is not None:
                        self.assertEqual(b.infer(j,n,Q(".01"),Q(0),t)["status"],expected)
                        self.assertNotEqual(b.infer(j-1,n,Q(".01"),Q(0),t)["status"],expected)

    def test_all_bipartitions(self):
        rng=np.random.default_rng(76681)
        # Random populations suffice for all pure probes, including block
        # memories, because each conditional phase unitary is diagonal.
        cuts=[(j,) for j in range(4)]+[(0,j) for j in range(1,4)]
        for t in [Q(1,50),Q(1,8),b.DEFAULT,Q(1,2),Q(4,7)]:
            u=ideal_phases(t)**2
            cap=float(b.ceilings(t)["biseparable_cap"])
            for split in cuts:
                sides=[list(split),sorted(set(range(4))-set(split))]
                probs=np.ones((500,16))
                for side in sides:
                    p=rng.dirichlet(np.ones(2**len(side))*.7,size=500)
                    j=((1-Z[:,side])//2)@np.array([2**i for i in range(len(side))])
                    probs*=p[:,j]
                self.assertTrue(np.allclose(probs.sum(axis=1),1))
                scores=.5+np.sqrt(np.maximum(0,1-np.abs(probs@u.T)**2)).mean(axis=1)/2
                self.assertLessEqual(max(scores),cap+1e-12)
            c=cos(2*atan(float(t)))
            for x,y in product(np.linspace(0,1,51),repeat=2):
                a=(1-(1-c)*x)*(1-(1-c)*y)
                d=(c+(1-c)*x)*(c+(1-c)*y)
                self.assertLessEqual(.5+(sqrt(1-a*a)+2*sqrt(1-d*d))/6,cap+1e-12)

    def test_derivative_and_polynomial_identity(self):
        from numpy.polynomial import Polynomial as Poly
        c=Poly([0,1])
        a=(1+c)*(1+2*c)
        u=2+4*c**2
        lhs=36*c-c*a**2-4*(1+4*c)*(1+c)*(1-c*c)
        rhs=(1-c)*(2*c-1)*(4-3*c+c**2+2*c**3)
        self.assertEqual(lhs,rhs)
        poly=a**2*a.deriv()**2*(36-u**2)-u**2*u.deriv()**2*(36-a**2)
        transformed=sum(p*(1+2*c)**i*(2+2*c)**(10-i) for i,p in enumerate(poly.coef))
        self.assertEqual(list(np.sign(transformed.coef)),[1]*8+[-1]*2)
        x,y=map(Q,b.optimum()["cos_phase"])
        self.assertGreater(b._derivative(x),0)
        self.assertLess(b._derivative(y),0)
        target=float(b.optimum()["separation"][0])
        self.assertAlmostEqual(target,.01274185489196,14)
        self.assertLess(target-float(b.ceilings()["separation_floor"]),.00000017)

    def test_robust_quartet(self):
        from quantum_ruler.isotope import proof,project,CORE
        data=b.quartet_designs()
        self.assertEqual(data["minimized_sites"],[[6,28,9,12]])
        rows=np.array(project(proof()["cases"]["wide"]))
        self.assertEqual(len(data["quartets"]),15)
        for item in data["quartets"]:
            points=rows[:,[CORE.index(i) for i in item["sites"]],:]
            matrix=points[:,:3,:]-points[:,3:,:]
            if item["flat_possible"]:
                self.assertLess(min(abs(np.linalg.det(matrix))),.1)
                continue
            targets=np.array(PATTERNS)
            rhs=(targets[:,:3]-targets[:,3:])/2
            sol=np.linalg.solve(matrix,np.repeat(rhs.T[None,:,:],len(matrix),axis=0))
            norms=(sol*sol).sum(axis=1)
            np.testing.assert_allclose(norms.max(axis=0),[float(Q(q["worst_norm_squared"])) for q in item["patterns"]],rtol=1e-10)

    def test_inference(self):
        path=Path(__file__).resolve().parents[1]/"examples"/"blind.json"
        d=json.loads(path.read_text())
        r=analyze_input(d)
        verify_input(d,r)
        self.assertEqual(r["status"],"four joined")
        self.assertEqual(r["wins_to_exclude_biseparable"],616158)
        self.assertAlmostEqual(float(r["joined_weight_lower"]),.2200237331,10)
        self.assertGreater(float(r["two_up_population_lower"]),.6071)
        for w,expect in [(100,"unresolved"),(616157,"beats product"),(616158,"four joined"),(799990,"inconsistent")]:
            z=analyze_input({**d,"correct":w})
            self.assertEqual(z["status"],expect)
            if expect=="inconsistent":
                self.assertIsNone(z["joined_weight_lower"])
                self.assertIsNone(z["two_up_population_lower"])
        for k,value in [("risk","1"),("channel_distance","-.02"),("correct",True),("sites",["a"]*4),
                        ("tan_half_phase","0.58"),("trials",0),("tan_half_phase",.25)]:
            self.assertRaises(ValueError,analyze_input,{**d,k:value})
        self.assertRaises(ValueError,verify_input,d,None)
        self.assertRaises(ValueError,verify_input,d,{**r,"status":"unresolved"})
        self.assertRaises(ValueError,b.analyzer,"++++",1,1,1)
        self.assertRaises(ValueError,b.analyzer,"++--",1,1,0)

    def test_power_and_critical_controls(self):
        p=b.plan()
        self.assertEqual(p["trials"],453566)
        gap=float(p["design_success_floor"])-float(p["corrected_biseparable_cap"])
        self.assertLess(sum(sqrt(log(1/risk)/(2*p["trials"])) for risk in (.01,.04)),gap)
        self.assertIsNone(b.plan(visibility=Q(".96"))["trials"])
        self.assertIsNone(b.plan(channel=Q(".005"))["trials"])
        # Revealing the pattern before input selection would invalidate
        # the single-vs-three bound, even with one completely idle site.
        t=b.DEFAULT
        c=cos(3*atan(float(t)))
        known=(1+sqrt(1-c**2))/2
        self.assertGreater(known,float(b.ceilings(t)["all_probes_cap"]))

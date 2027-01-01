"""Thermal pair bounds checked against direct complex Gibbs matrices."""
from decimal import Decimal, localcontext
from fractions import Fraction as Q
import json
from math import exp
from pathlib import Path
from unittest import TestCase

import numpy as np

from quantum_ruler import pair_heat as ph
from quantum_ruler.contracts import analyze_input,verify_input
from tests.test_hot_legs import _exp_hermitian as eh, _place

ROOT=Path(__file__).resolve().parents[1]
PAULI=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex)
S=PAULI/2
SS=sum(np.kron(x,x) for x in S)
P=np.eye(4)/4-SS
YY=np.kron(PAULI[1],PAULI[1])
KB=.08617333


def concurrence(r):
    d,u=np.linalg.eigh(r)
    t=(u*np.sqrt(np.maximum(d,0)))@u.conj().T
    singular=np.linalg.svd(t@YY@t.T,compute_uv=False)
    return max(0.,2*singular[0]-sum(singular))


def partial_pair(state):
    k=len(state)//4
    return np.trace(state.reshape(4,k,4,k),axis1=1,axis2=3)


def hermitian(rng,n):
    a=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    return (a+a.conj().T)/np.sqrt(n)


def scaled(h,w):
    return h*(w/np.ptp(np.linalg.eigvalsh(h)))


def tensor(m):
    return sum(m[i,j]*np.kron(S[i],S[j]) for i in range(3) for j in range(3))


class ThermalPair(TestCase):
    def test_exponents(self):
        with localcontext() as ctx:
            ctx.prec=104
            for v in ("0",".000000000001",".1111111","1","1.375","3.99","4.15","30","159.9","160"):
                actual=Q(Decimal(v).exp())
                self.assertLessEqual(ph.exp_lo(Q(v)),actual)
                self.assertGreaterEqual(ph.exp_hi(Q(v)),actual)
            self.assertRaises(ValueError,ph.exp_hi,Q(161))

    def test_isolated(self):
        for t in (1,3,4,5,7,50):
            for j in (Q(0),Q(".4"),Q(".5"),Q(".9")):
                a,b,c,_=ph.evaluate((Q(t),)*2,(j,j),Q(0))
                y=1/(1+3*exp(-float(j)/(KB*t)))
                self.assertLessEqual(float(a),y+1e-13)
                self.assertLessEqual(y,float(b)+1e-13)
                self.assertLessEqual(abs(float(c)-max(0,2*y-1)),1e-5)
                self.assertAlmostEqual(max(0,2*y-1),
                    concurrence(y*P+(1-y)*(np.eye(4)-P)/3),12)

    def test_arbitrary_bath_and_defect(self):
        rng=np.random.default_rng(603168)
        count=0
        for t,j,w,d in [(3,.44,.16,.01),(5,.445,.08,0),(7,.39,.35,.06),(4.7,.45,.09,.015)]:
            a,b,c,_=ph.evaluate((Q(t),)*2,(Q(j),)*2,Q(w),Q(d))
            for dim in (1,2,3,5):
                for _ in range(9):
                    h=hermitian(rng,dim)
                    u=sum(np.kron(_place(x,[i],2),hermitian(rng,dim))
                          for x in S for i in (0,1))
                    H=np.kron(np.eye(4),h)-j*np.kron(P,np.eye(dim))
                    H+=scaled(u,w)+scaled(hermitian(rng,4*dim),d)
                    state=eh(-H/(KB*t))
                    pair=partial_pair(state)/np.trace(state)
                    y=np.trace(P@pair).real
                    self.assertTrue(float(a)-1e-12<=y<=float(b)+1e-12)
                    actual=concurrence(pair)
                    self.assertLessEqual(actual,float(c)+1e-12)
                    self.assertGreaterEqual(actual,2*float(a)-1-1e-12)
                    count+=int(actual>max(0,2*y-1)+1e-4)
        # The direct concurrence bound really is needed for these states.
        self.assertGreater(count,10)

    def test_exchange_and_dyson(self):
        rng=np.random.default_rng(273811)
        for mode in ("distinct","exchange"):
            for t,j,l in ((4.,.44,.16),(7.,.444,.162),(7.,.05,.12),(8.,.64,.025)):
                a,b,c,cert=ph.evaluate((Q(t),)*2,(Q(j),)*2,Q(l),mode=mode)
                self.assertEqual(cert["dyson"] is not None,t>=7)
                for _ in range(20):
                    # Random anisotropy, improper rotations, sign changes and
                    # shared neighbors. The outer state has no symmetry.
                    sites=5
                    bath=hermitian(rng,8)
                    base=np.kron(np.eye(4),bath)-j*np.kron(P,np.eye(8))
                    V=np.zeros_like(base)
                    for i,neighbors in enumerate(([2,3],[4] if mode=="distinct" else [2,4])):
                        weights=rng.dirichlet(np.ones(len(neighbors)))
                        for k,w in zip(neighbors,weights):
                            mat=rng.normal(size=(3,3))
                            mat*=l*w/np.linalg.norm(mat,ord=2)
                            V+=_place(tensor(mat),[i,k],sites)
                    H=base+V
                    beta=1/(KB*t)
                    state=eh(-H*beta)
                    pair=partial_pair(state)/np.trace(state)
                    y=np.trace(P@pair).real
                    actual=concurrence(pair)
                    self.assertLessEqual(np.trace(state).real/np.trace(eh(-base*beta)).real,
                                         float(cert["ratio_ceiling"])+1e-12)
                    self.assertTrue(float(a)-1e-12<=y<=float(b)+1e-12)
                    self.assertLessEqual(actual,float(c)+1e-12)
                    if cert["dyson"]:
                        lo,hi=map(float,cert["dyson"]["singlet_interval"])
                        self.assertTrue(lo<=y<=hi)

    def test_opposite_contacts_and_same_contacts(self):
        # The two second-order kernels have opposite signs. An exactly
        # shared exterior spin selects one channel at a time. The outside
        # field makes the reference and the contacts noncommuting.
        t=7
        j=.44
        beta=1/(KB*t)
        H=-j*np.kron(P,np.eye(2))+np.kron(np.eye(4),.25*PAULI[2])
        f=1/(1+3*exp(-beta*j))
        for sign in (-1,1):
            V=_place(SS,[0,2],3)+sign*_place(SS,[1,2],3)
            for l in (.001,.01,.15):
                cert=ph.evaluate((Q(t),)*2,(Q(j),)*2,Q(l),mode="exchange")[3]["dyson"]
                state=eh(-beta*(H+l*V))
                diff=(np.trace(P@partial_pair(state))/np.trace(state)).real-f
                self.assertLess(sign*diff,0)
                cost=cert["negative_second_cost" if sign==1 else "positive_second"]
                self.assertLessEqual(abs(diff),float(cost)+float(cert["higher_orders"]))

    def test_exterior_spin_and_filtered_witnesses(self):
        # Outside the scope of exchange mode. Exterior spin ten in a
        # large field, diagonal in its magnetic quantum numbers.
        total=np.zeros((4,4),complex)
        beta=1/(4*KB)
        for c in range(-10,11):
            for d in range(-10,11):
                block=-.44*P+.162*(c*np.kron(S[2],np.eye(2))+d*np.kron(np.eye(2),S[2]))
                total+=exp(-10*(20-c-d)*beta)*eh(-beta*block)
        rho=total/np.trace(total)
        self.assertAlmostEqual(np.trace(rho@P).real,.031296,5)
        self.assertLess(concurrence(rho),.006)
        r=analyze_input(json.loads((ROOT/"examples/pair-heat.json").read_text()))
        self.assertIn("exterior spin-half",r["required_model"])
        self.assertIn("Global Gibbs",r["required_model"])
        # The improved singlet ceiling alone does not settle concurrence.
        result=ph.summarize((Q(1),)*2,(Q(".086173"),)*2,Q(".0430865"),mode="exchange")
        self.assertEqual(result["status"],"open")
        self.assertEqual(result["singlet"][1],"0.491124632998")
        self.assertEqual(result["concurrence"][1],"0.074025804543")

    def test_profiles_and_contract(self):
        d=json.loads((ROOT/"examples/pair-heat.json").read_text())
        r=analyze_input(d)
        verify_input(d,r)
        self.assertEqual(r["concurrence"][0],"0.012331927028")
        self.assertEqual(r["status"],"entangled")
        self.assertRaises(ValueError,verify_input,d,None)
        self.assertRaises(ValueError,verify_input,d,dict(r,status="open"))
        for change in [dict(mode="shared"),dict(kind="measurement"),dict(budget_meV=True),
                       dict(temperature_K=["0","2"]),dict(exchange_meV=["-.1","1"]),
                       dict(extra_width_meV="-0.1")]:
            self.assertRaises(ValueError,analyze_input,dict(d,**change))
        for name in ph.br.TABLE["scenarios"]:
            self.assertEqual(ph.copper((Q("4.19"),)*2,name)["status"],"entangled")
            self.assertEqual(ph.copper((Q("5.05"),)*2,name)["status"],"separable")
            self.assertEqual(ph.copper((Q("6.9555"),Q("7.0556")),name,mode="width")["status"],"separable")
            self.assertEqual(ph.copper((Q(".001"),)*2,name)["status"],"open")
        self.assertEqual(ph.copper((Q("4.2"),)*2)["status"],"open")
        self.assertEqual(ph.copper((Q("5.04"),)*2,"aggregate")["status"],"open")

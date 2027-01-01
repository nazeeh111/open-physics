"""Test the concurrence theorem directly on the physical spins."""
from fractions import Fraction as Q
import json
from math import sqrt
from pathlib import Path
import unittest

import numpy as np

from quantum_ruler import order
from quantum_ruler.contracts import analyze_input,verify_input
from tests.test_valence import X,Y,S,D,SINGLET,EDGES,partial,projector,concurrence

DIAGONALS=((0,2),(1,3))
TRIP=np.array([0,1,1,0])/sqrt(2)
PICK=np.kron(TRIP,TRIP).reshape(2,2,2,2).transpose(0,2,1,3).ravel()
PICK*=np.sign(PICK@S)


def extremizer(p,q):
    if p<=.25:
        return D
    a=sqrt(p)
    b=max(sqrt(q),(a+sqrt((1-p)/3))/2)
    h=sqrt(max(0,1-(a-b)**2-(a+b)**2/3)/6)
    return (a-b)*D+((a+b)/sqrt(3)-sqrt(3)*h)*S+3*h*PICK


def random_unitary(rng):
    z=rng.normal(size=(2,2))+1j*rng.normal(size=(2,2))
    a,b=np.linalg.qr(z)
    return a@(np.diag(np.diag(b)/abs(np.diag(b))))


def targets(rng):
    a,b,c,d=[np.kron(np.eye(2),random_unitary(rng))@SINGLET for _ in range(4)]
    return (np.kron(a,b),np.kron(c,d).reshape((2,)*4).transpose(0,2,3,1).ravel())


class Order(unittest.TestCase):
    def test_full_state_attains_both_ceilings_and_side_floors(self):
        self.assertAlmostEqual(PICK@S,1/sqrt(3))
        self.assertAlmostEqual(PICK@D,0)
        cases=[(Q(i,20),Q(j,20)) for i in range(21) for j in range(i+1)]
        cases+=[(Q(x),Q(y)) for x,y in [('.78','.66'),('.72','.66'),('.76','.64'),('.75','.63'),
                                         ('.751','.72'),('.86','.5'),('1','.25'),('.99','.12')]]
        count=0
        for p,q in cases:
            result=order.first(p,q)
            if result["status"]=="inconsistent":
                self.assertGreater(float(p),.75)
                self.assertGreater(sqrt(float(q)),(sqrt(float(p))+sqrt(3*(1-float(p))))/2-1e-12)
                continue
            z=extremizer(float(p),float(q))
            self.assertAlmostEqual(z@z,1)
            self.assertGreaterEqual((z@X)**2+1e-12,float(p))
            self.assertGreaterEqual((z@Y)**2+1e-12,float(q))
            rho=projector(z)
            side=[concurrence(partial(rho,*e)) for e in EDGES]
            diag=[concurrence(partial(rho,*e)) for e in DIAGONALS]
            for c in diag:
                self.assertAlmostEqual(c,float(result["diagonal_upper_each"]),6,(p,q,diag))
            self.assertTrue(result["advantage_sharp"])
            wanted=[max(0,float(2*u-1)) for u in (p,p,q,q)]
            np.testing.assert_allclose(side,wanted,atol=5e-8)
            self.assertAlmostEqual(min(side)-max(diag),float(result["advantage_lower"]),6)
            if p>Q(1,4):
                x=sqrt(float(p))
                y=max(sqrt(float(q)),(x+sqrt((1-float(p))/3))/2)
                a,b=x-y,(x+y)/3
                h=sqrt(max(0,1-a*a-3*b*b)/6)
                for k,e in enumerate(EDGES):
                    u=b-a if k<2 else b+a
                    probs=[(x if k<2 else y)**2,(u-4*h)**2/4,(u+2*h)**2/4,(u+2*h)**2/4]
                    np.testing.assert_allclose(np.linalg.eigvalsh(partial(rho,*e)),sorted(probs),atol=1e-13)
            count+=1
        self.assertGreater(count,165)

    def test_final_margin_is_sharp(self):
        for n in range(101):
            r=max(.25,n/100)
            self.assertTrue(order.last(Q(n,100))["advantage_sharp"])
            z=sqrt(r)*D+sqrt(1-r)*S
            rho=projector(z)
            d=[concurrence(partial(rho,*e)) for e in DIAGONALS]
            s=[concurrence(partial(rho,*e)) for e in EDGES]
            self.assertAlmostEqual(min(d)-max(s),float(order.last(Q(n,100))["advantage_lower"]),6)

    def test_independent_bond_frames_and_nonunitary_filters(self):
        # Direct 16-dimensional computation of both compressed resolvent
        # entries, with arbitrary output bases and unequal filter weights.
        rng=np.random.default_rng(840211)
        for _ in range(240):
            a,b=targets(rng)
            t=1+10**rng.uniform(-2,2)
            u,v=1/(t-1),1/(t+1)
            z=10**rng.uniform(-3,3)
            w=np.diag([z,0.,0.,1/z])
            w[1,2]=w[2,1]=1
            basis=np.kron(random_unitary(rng),random_unitary(rng))
            r=np.linalg.inv(t*np.eye(4)+basis@w@basis.conj().T)
            r4=np.kron(r,np.eye(4)).reshape((2,)*8).transpose(0,2,1,3,4,6,5,7).reshape(16,16)
            p=np.column_stack([a,b])
            k=p.conj().T@r4@p
            self.assertLessEqual(abs(k[0,1]),(u+v)/4+1e-9)
            np.testing.assert_allclose(k.diagonal(),np.trace(r)/4,atol=1e-10)
            self.assertLessEqual(np.trace(r).real,u+3*v+1e-9)

    def test_random_mixed_inputs(self):
        # Biased toward large coincidences. Small perturbations of both targets
        # and additional coherent noise leave no spin or axis symmetry.
        rng=np.random.default_rng(5488)
        used=0
        for i in range(250):
            if i%2:
                a,b=targets(rng)
            else:
                a=X
                axis=random_unitary(rng)
                b=(np.kron(axis,np.eye(8))@Y)
            b=b*np.exp(-1j*np.angle(np.vdot(a,b)))
            z=a+rng.uniform(.05,1.1)*b+.04*(rng.normal(size=16)+1j*rng.normal(size=16))
            z/=np.linalg.norm(z)
            f=rng.uniform(.85,1.)
            w=rng.normal(size=16)+1j*rng.normal(size=16)
            rho=f*projector(z)+(1-f)*projector(w/np.linalg.norm(w))
            p,q=[Q(str(float(np.vdot(k,rho@k).real))) for k in (a,b)]
            result=order.first(p,q)
            self.assertNotEqual(result["status"],"inconsistent")
            for e in DIAGONALS:
                c=concurrence(partial(rho,*e))
                self.assertLessEqual(c,float(result["diagonal_upper_each"])+1e-7)
            if float(result["diagonal_upper_each"])<.95:
                used+=1
        self.assertGreater(used,140)

    def test_order_transitions(self):
        inputs=json.loads((Path(__file__).resolve().parents[1]/"examples/order.json").read_text())
        out=analyze_input(inputs)
        self.assertEqual(out["status"],"strict reversal")
        self.assertGreater(Q(out["diagonal_change_lower_each"]),Q('.32599'))
        self.assertLess(Q(out["horizontal_change_upper_each"]),Q('-.04109'))
        self.assertGreater(Q(out["vertical_change_upper_each"]),0)
        verify_input(inputs,out)
        self.assertRaises(ValueError,verify_input,inputs,{**out,"status":"unresolved"})
        self.assertRaises(ValueError,verify_input,inputs,None)
        self.assertRaises(ValueError,analyze_input,{**inputs,"sites":list("1224")})
        self.assertRaises(ValueError,order.first,0,Q(1))
        self.assertRaises(ValueError,order.first,Q(1),Q(-1))
        self.assertEqual(order.first(Q('.8'),Q('.8'))["status"],"inconsistent")
        self.assertEqual(order.last(Q('.75'))["status"],"unresolved")
        self.assertEqual(order.last(Q('.75')+Q(1,10**50))["status"],"diagonals stronger")
        a=order.tolerance(Q('.78'),Q('.66'))
        self.assertEqual(a,{"sufficient":"0.036853289216","insufficient":"0.036853289217"})
        self.assertEqual(order.first(Q('.94'),Q(0))["diagonal_upper_each"],"0.000000000000")
        self.assertEqual(order.first(Q('.75'),Q('.75'))["diagonal_upper_each"],"0.000000000000")
        self.assertEqual(order.first(Q('.25'),Q('.25'))["diagonal_upper_each"],"1.000000000000")
        self.assertIsNone(order.tolerance(Q('.1'),Q('.25')))
        # The margin vanishes exactly at these rational pairs.
        for p,q in ((Q(2,3),Q(2,3)),(Q(144,194),Q(121,194))):
            self.assertEqual(order.first(p,q)["status"],"unresolved")
            self.assertEqual(order.first(p,q+Q(1,10**50))["status"],"sides stronger")
            self.assertEqual(order.first(p,q-Q(1,10**50))["status"],"unresolved")

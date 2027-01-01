"""Finite spin matrices and independent checks of the field transfer."""
from fractions import Fraction as Q
from math import cosh,exp,log,sqrt
from pathlib import Path
import json
from unittest import TestCase

import numpy as np

from quantum_ruler import field_filter as f
from quantum_ruler.contracts import analyze_input,verify_input
from tests.test_hot_legs import _exp_hermitian as eh, _place, _partial_transpose as pt


def entropy(rho):
    x=np.linalg.eigvalsh(rho)
    return -sum(u*log(u) for u in x if u>0)


def normalized(x):
    return x/np.trace(x)


def transfer(a,k):
    d=eh(k/2)
    sigma=normalized(d@eh(a)@d)
    initial=-entropy(sigma)-np.trace(sigma@(a+k)).real+log(np.trace(eh(a+k)).real)
    z=d@a@eh(-k/2)
    high=np.trace(sigma@(z-a)).real
    bound=max(np.linalg.eigvalsh((z+z.conj().T)/2-a))
    return initial,high,bound


def ladder(n):
    d=np.array([[1,0,0,0],[0,-1,2,0],[0,2,-1,0],[0,0,0,1]],float)/4
    z=np.diag([.5,-.5])
    m=[_place(z,[j],2*n)+_place(z,[j+n],2*n) for j in range(n)]
    leg=sum(_place(d,[k+j,k+(j+1)%n],2*n) for k in (0,n) for j in range(n))
    rung=sum(_place(d,[j,j+n],2*n) for j in range(n))
    return m,leg,rung


class Transfer(TestCase):
    def test_log_inequality_noncommuting(self):
        rng=np.random.default_rng(87641)
        for n in [2,4,8]:
            for _ in range(25):
                def random():
                    a=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
                    return (a+a.conj().T)/sqrt(4*n)
                u,v,w=transfer(random(),random())
                self.assertGreaterEqual(u,-1e-12)
                self.assertLessEqual(u,v+1e-11)
                self.assertLessEqual(v,w+1e-11)

    def test_actual_ladder_filter(self):
        n=3
        spins,leg,rung=ladder(n)
        a=-1.4*leg-.82*rung
        magnet=sum(spins)
        for value in (0,.16,.73,1.3):
            # One unfiltered column and two opposite transition steps.
            k=value*spins[0]
            loss,high,b=transfer(a,k)
            self.assertLessEqual(loss,high+1e-11)
            self.assertLessEqual(high,b+1e-11)
            self.assertLessEqual(b,2*1.4*(cosh(value/2)-1)+1e-11)
            self.assertLessEqual(1.4*(cosh(value/2)-1),
                                 1.4*float(f._cost(Q(str(value)),1))+1e-13)
            field=normalized(eh(a+value*magnet))
            undo=eh(-value*magnet/2)
            restored=normalized(undo@field@undo)
            np.testing.assert_allclose(restored,normalized(eh(a)),atol=1e-12)
            # Verify the full-field PPT inertia on the two sides of the
            # partial-transpose transition, without assuming PPT suffices.
            for mult in (.1,3.):
                s0,s1=[np.linalg.eigvalsh(pt(normalized(eh(mult*a+j*magnet)),n)) for j in (0,value)]
                self.assertEqual(sum(s0<0),sum(s1<0))
                self.assertEqual(s0[0]<0,mult>1)

    def test_window_and_visibility(self):
        root=Path(__file__).resolve().parents[1]
        inp=json.loads((root/"examples/field-filter.json").read_text())
        r=analyze_input(inp)
        verify_input(inp,r)
        self.assertEqual(r["core_columns"],2259758)
        self.assertEqual(r["ramp_steps"],141341)
        self.assertEqual(r["filtered_columns"],2542438)
        self.assertEqual(r["visibility"]["down_spin_upper_exponent"],80)
        self.assertEqual(r["visibility"]["copies_lower_exponent_for_95_percent"],73)
        self.assertEqual(r["visibility"]["distance_upper_exponent"],73)
        self.assertEqual(r["visibility"]["distance_coefficient_upper"],"0.508487600000")
        self.assertGreater(float(r["visibility"]["copies_coefficient_lower"]),4.5)
        self.assertGreater(float(r["filtered_unwrapped_fraction_lower"]),.00226)
        self.assertEqual(r["success_lower_exponent"],1709115237)
        self.assertRaises(ValueError,verify_input,inp,{**r,"core_columns":1000})
        self.assertRaises(ValueError,verify_input,inp,None)
        self.assertRaises(ValueError,analyze_input,{**inp,"target_rungs":True})
        self.assertRaises(ValueError,analyze_input,{**inp,"temperature_K":"0"})
        self.assertRaises(ValueError,analyze_input,{**inp,"field_T":"-4"})
        self.assertEqual(f.plan(Q(".07"),Q(40),168)["status"],"open")
        self.assertEqual(f.plan(Q("2.73"),Q(40))["status"],"joined factor required")
        self.assertEqual(f.plan(Q("2.731"),Q(40))["status"],"open")
        self.assertLessEqual(float(f.LOG10_LO),log(10))
        self.assertLessEqual(log(10),float(f.LOG10_HI)+1e-15)
        for T,h in ((".07",167),("1.5",12),("2.6",1)):
            for field in (0,1,7,31,35,40,52,100):
                report=f.plan(Q(T),Q(field),h)
                self.assertEqual(report["status"],"joined factor required")
                m=report["core_columns"]
                length=report["ramp_steps"]
                self.assertEqual(m%2,0)
                self.assertEqual(report["filtered_columns"],m+2*(length-1))
                delta=max(float(Q(a["upper"])) for a in report["pressure_checks"])
                w=(.183328+.143191)/2
                safe=1-(1/.030558+(max(8,h-1)/w if h>1 else 0))*delta-(h-1)/m
                self.assertAlmostEqual(float(report["filtered_unwrapped_fraction_lower"]),safe,10)
                self.assertGreaterEqual(safe,float(report["bulk_zero_field_margin"])/2-1e-10)
                p=report["visibility"]
                k=p["down_spin_upper_exponent"]
                if k:
                    cap=(field*.057883*2.125-3.8)/(.086174*float(T))-1
                    self.assertLessEqual(k*log(10),cap+1e-10)
                    n=2*report["filtered_columns"]
                    e=p["copies_lower_exponent_for_95_percent"]
                    if e:
                        self.assertLessEqual(e*log(10),cap+log(log(10)*.90/n)+1e-10)
                    d=p["distance_upper_exponent"]
                    if d:
                        self.assertLessEqual(d*log(10),cap-log(n)+1e-10)
                        q=n*10.**(-k)
                        self.assertGreaterEqual(float(p["distance_coefficient_upper"]),
                                                n/10**(k-d)-1e-14)
                        self.assertLessEqual(float(p["copies_coefficient_lower"]),
                                             (1-q)*log(10)*10**(k-d)/n+1e-11)

    def test_magnon_bound_and_distinguishability(self):
        m,leg,rung=ladder(3)
        for b in (4.5,7.,11.):
            ham=1.48*leg+.84*rung-b*sum(m)
            off=ham-ham[0,0]*np.eye(64)
            count=3*np.eye(64)-sum(m)
            self.assertGreaterEqual(min(np.linalg.eigvalsh(off-(b-3.8)*count)),-1e-12)
            state=normalized(eh(-off))
            density=np.trace(count@state)/6
            self.assertLessEqual(density,exp(1-(b-3.8)))
            distance=sum(abs(np.linalg.eigvalsh(state-np.diag([1]+[0]*63))))/2
            self.assertAlmostEqual(distance,1-state[0,0],12)
            self.assertLessEqual(distance,6*density+1e-12)
            reduced=np.trace(state.reshape(4,16,4,16),axis1=1,axis2=3)
            rho=reduced
            for copies in (1,2,3):
                target=np.zeros_like(rho)
                target[0,0]=1
                d=sum(abs(np.linalg.eigvalsh(rho-target)))/2
                self.assertAlmostEqual(d,1-reduced[0,0]**copies,12)
                self.assertLessEqual(d,2*copies*density+1e-12)
                rho=np.kron(rho,reduced)

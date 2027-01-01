"""Direct concurrence, joint entropy and two-way conditional entropy."""
from fractions import Fraction as Q
from math import acosh,asinh,cosh,exp,sqrt,tanh
import numpy as np
from unittest import TestCase
from quantum_ruler import entropy_paths as ep
from tests.test_pair_heat import concurrence
from tests.test_entropy_paths import S,jcond,L,component,unit,reduce_to


class EntropyAmount(TestCase):
    def test_sharpness(self):
        for r,t,k,func,upper in ((1/3,sqrt(2)/3,asinh(1),jcond,L),
                                 (1/4,sqrt(5)/4,acosh(1.5),S,2*L)):
            rho=component(r,r,t)
            self.assertAlmostEqual(concurrence(rho),t,12)
            self.assertAlmostEqual(func(rho)+k*t,upper,12)
            self.assertGreater(func(rho)+(k+1e-7)*t,upper)
        self.assertLessEqual(float(ep.PATH_PRICE),asinh(1))
        self.assertLessEqual(float(ep.MATCH_PRICE),acosh(1.5))
        self.assertAlmostEqual(float(ep.PATH_PRICE),asinh(1),13)
        self.assertAlmostEqual(float(ep.MATCH_PRICE),acosh(1.5),13)

    def test_mixed_inputs(self):
        rng=np.random.default_rng(77429)
        for dim in (1,2,4,5,12):
            for _ in range(90):
                x=rng.normal(size=(4,dim))+1j*rng.normal(size=(4,dim))
                rho=unit(x@x.conj().T)
                c=concurrence(rho)
                self.assertLessEqual(S(rho)+c*acosh(1.5),2*L+1e-10)
                self.assertLessEqual(jcond(rho)+c*asinh(1),L+1e-10)

    def test_path_and_matching(self):
        # Tensor product gives equality for the matching. Holes and
        # overlapping neighboring links use the separate path coefficient.
        pair=component(.25,.25,sqrt(5)/4)
        state=np.kron(pair,np.kron(pair,pair))
        s=S(state)
        c=[concurrence(reduce_to(state,[i,i+1],6)) for i in range(5)]
        self.assertLessEqual(sum(c)*asinh(1),6*L-s)
        self.assertAlmostEqual(sum(c[::2])*acosh(1.5),6*L-s,11)
        report=ep.matching(Q(str(s/6)),Q(".65"),Q(0))
        self.assertAlmostEqual(float(report["warm_mean_concurrence_upper"]),sum(c[::2])/3,10)

    def test_support_function(self):
        for k in (L,.8,.88,1.,1.5,2.):
            r=1/sqrt(1+4*cosh(k)**2)
            m=component(r,r,(1-r)*tanh(k))
            r2=1/(1+2*cosh(k))
            q=component(r2,r2,(1-r2)*tanh(k))
            self.assertAlmostEqual(exp(S(q)+k*concurrence(q)),1+2*cosh(k),11)
            self.assertAlmostEqual(exp(jcond(m)+k*concurrence(m)),(1+sqrt(1+4*cosh(k)**2))/2,11)

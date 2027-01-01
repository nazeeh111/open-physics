"""Independent tests of directional bounds and finite momentum windows."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import cos, pi
import unittest
import numpy as np

from quantum_ruler.catalog import SOURCES
from quantum_ruler.directions import (cap, fisher, sensor, size_cap, split, study,
                                      triangle_cap, weighted)
from tools.triangular import (canonical, clusters, matrix, prove_bound,
                              scaled_cos, SCALE, verify_cloud)


def direct(points, q, weights):
    """Full matrices of the two quadratures, no sector or dot-product formula."""
    x = np.array([[0.,.5],[.5,0.]])
    ops = [x, np.array([[0,-.5j],[.5j,0.]]), np.diag([.5,-.5])]
    n = len(points)
    h = np.zeros((1<<n,1<<n),dtype=complex)
    for s,p in zip(ops,weights):
        if not p:
            continue
        v = np.zeros_like(h)
        for i,t in enumerate(points):
            m = np.eye(1)
            for j in range(n):
                m = np.kron(m, s if i==j else np.eye(2))
            v += m*np.exp(2j*pi*np.dot(t,q))
        h += float(p)*(v.conj().T@v)
    return np.linalg.eigvalsh(h)[-1]*4/n


class Directions(unittest.TestCase):
    def test_thresholds(self):
        self.assertEqual(cap(1,3),Q(2,3))
        self.assertEqual(cap(1,3,regional=True),1)
        self.assertEqual(cap(7,3),Q(25,7))
        for response in ('one','two','trace','star','star-box'):
            for k in range(1,21):
                val = size_cap(k,sensor(response))
                equal=2 if response=='trace' and k==3 else k
                greater=4 if response=='trace' and k==2 else k+1
                self.assertEqual(fisher(val,response)["depth_lower"], equal)
                self.assertEqual(fisher(val+Q(1,10**7),response)["depth_lower"], greater)
        with self.assertRaises(ValueError):
            split([Q(3,5)]*3)
        with self.assertRaises(ValueError):
            fisher(Q(-1,5))

    def test_real_cases(self):
        f = fisher(Q("3.2"),'trace',True)
        self.assertEqual((f['depth_lower'],f['planar_diameter_squared_or_interlayer_lower']),(6,9))
        f = fisher(Q('2.51'),'trace',True)
        self.assertEqual(f['planar_diameter_squared_or_interlayer_lower'],0)
        self.assertEqual(fisher(Q('.74'),'trace')['intersection_if_dephased'],1)
        self.assertEqual(fisher(Q('.74'),'trace')['depth_lower'],2)
        self.assertEqual(fisher(Q('.74'),'star')['depth_lower'],2)
        self.assertEqual(fisher(Q('.74'),'star-box')['depth_lower'],1)
        self.assertEqual(fisher(Q("3.58"),'trace')['depth_lower'],8)
        self.assertEqual(fisher(Q("3.44"),'two')['depth_lower'],6)
        self.assertEqual(study(SOURCES['kcuf3'])['rows'][-1]['density_lower'],'2.75200')
        self.assertEqual(len(study(SOURCES['kybse2'],True)['rows']),21)

    def test_odd_spin_and_arbitrary_phase(self):
        # At arbitrary q the operators need not be a single Hermitian mode.
        rng = np.random.default_rng(1499)
        for n in range(2,7):
            for q in [[.5,0],[.27,.312],rng.random(2)]:
                shape = tuple((i,0) for i in range(n))
                for axes,key in enumerate(('one','two','trace'),1):
                    actual = direct(shape,q,sensor(key)[0])
                    # direct() measures the uncentered second moment. It
                    # does not subtract the unavoidable trimer polarization.
                    second=cap(n,axes,regional=True)
                    self.assertLessEqual(actual,float(second)+1e-11)
                    if q[0]==.5:
                        self.assertAlmostEqual(actual,float(second))

    def test_sector(self):
        cloud = [(0,0),(0,1),(1,1),(2,1),(2,2)]
        q = (Q(1,3)-Q(1,40),Q(1,3))
        c = np.array([scaled_cos(2*((a-u)*q[0]+(b-v)*q[1]))
                      for (a,b),(u,v) in combinations(cloud,2)])
        n = len(cloud)
        for axes,key in ((2,'two'),(3,'trace')):
            val = direct(cloud,np.array([float(v) for v in q]),sensor(key)[0])
            best = max(np.linalg.eigvalsh(matrix(n,k,axes,c)/SCALE)[-1]
                       for k in range(n//2+1))
            self.assertAlmostEqual(val,1+4*best/(n*axes))
        x=np.array([[1,2],[2,1]],dtype=np.int64)*SCALE
        self.assertTrue(prove_bound(x,4*SCALE))
        self.assertFalse(prove_bound(x,2*SCALE))

    def test_diameter_enumeration(self):
        # Independent subsets of the 3 by 3 translated box.
        sites = list(product(range(3),repeat=2))
        ok=set()
        for k in range(4,10):
            for subset in combinations(sites,k):
                if all((x-u)**2+(y-v)**2-(x-u)*(y-v)<7
                       for (x,y),(u,v) in combinations(subset,2)):
                    ok.add(canonical(subset))
        self.assertEqual(ok,set(clusters(7)))
        self.assertEqual(len(clusters(9)),329)
        peak = [(0,0),(0,1),(1,0),(1,2),(2,1),(2,2)]
        self.assertAlmostEqual(direct(peak,[1/3]*2,sensor("trace")[0]), 2.5)
        self.assertGreater(verify_cloud(peak,3,Q("2.51"))[0],1)
        self.assertRaises(ArithmeticError,verify_cloud,peak,3,Q("2.499"))

    def test_box(self):
        # All ratios in the g box are bounded by its endpoints.
        for i in range(101):
            t=Q(3,8)+Q(i,100)*(Q(6,7)-Q(3,8))
            w=(1/(2+2*t*t),1/(2+2*t*t),t*t/(1+t*t))
            for s in (7,9):
                self.assertLessEqual(triangle_cap(s,[w]),triangle_cap(s,sensor('star-box')))
            self.assertAlmostEqual(float(weighted(w,(Q(1),Q(1),Q(2,3)))),1-float(min(w)))

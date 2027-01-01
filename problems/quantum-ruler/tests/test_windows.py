"""Independent full-spin checks of both integer comparison kernels."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial
from pathlib import Path
import unittest
import numpy as np

from quantum_ruler.geometry import LEFT, RIGHT
from quantum_ruler.thermal import checked_square, log_partition, matrices
from quantum_ruler.windows import Graph, ring_lower, prove_zero_sector, make_graph
from tools.pressure import pressure
from tools.verify import compile_tool


def full_spectrum(graph):
    n = len(graph.fields)
    if n > 10:
        raise ValueError("tiny graphs only")
    z = np.diag([-.5,.5])
    x = np.array([[0,1],[1,0]])/2
    y = np.array([[0,1j],[-1j,0]])/2
    def op(d):
        out = np.array([[1.]])
        for i in range(n):
            out = np.kron(out,d.get(i,np.eye(2)))
        return out
    h = -sum(float(w)*op({i:z}) for i,w in enumerate(graph.fields))
    for i,j,w in graph.edges:
        h += float(w)*sum(op({i:k,j:k}).real for k in (x,y,z))
    return np.linalg.eigvalsh(h)


def ring(n,r):
    return Graph([(-1)**(i+j) for i in range(n) for j in range(2)],
                 [(i,(i+2)%(2*n),Q(1)) for i in range(2*n)]+
                 [(i,i+1,r) for i in range(0,2*n,2)], [Q(0)]*(2*n))


class Comparisons(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.kernel = compile_tool("positive",Path("build"))
        cls.periodic = compile_tool("ring",Path("build"))

    def test_dimer_sector_only(self):
        g = Graph([1,-1],[(0,1,Q(1))],[Q(2)]*2)
        b = prove_zero_sector(self.kernel,[("uniform",g,Q(0),1e-7)])
        self.assertEqual(b["uniform"],-Q(3,4))
        self.assertAlmostEqual(full_spectrum(g)[0],-1.75)

    def test_pair_boundary(self):
        for r,t in product([LEFT,RIGHT],[Q(0),Q(1,4),Q(1,2)]):
            g = make_graph("pair",r,t)
            y = prove_zero_sector(self.kernel,[("two",g,Q(0),1e-7)])["two"]
            diff = full_spectrum(g)[0]-float(y)
            self.assertTrue(-1e-12 <= diff < 2e-6)

    def test_ring(self):
        for r in (LEFT, RIGHT,Q(7,10)):
            g = ring(4,r)
            bound = ring_lower(self.periodic,4,[r])[0]
            diff = full_spectrum(g)[0]/8-float(bound)
            self.assertTrue(-1e-12 <= diff < 1e-5)
            small = prove_zero_sector(self.kernel,[("ring",g,Q(0),1e-7)])
            self.assertLess(abs(small["ring"]/8-bound),1e-5)

    def test_orbit_agreement(self):
        ratios = (LEFT,RIGHT)
        lower = ring_lower(self.periodic,8,ratios)
        for x,r in zip(lower,ratios):
            plain = prove_zero_sector(self.kernel,[("plain",ring(8,r),Q(0),1e-6)])
            self.assertLess(abs(plain['plain']/16-x),1e-5)

    def test_burnside(self):
        # Count fixed balanced words from cycles without enumerating representatives.
        total = 0
        for shift, direction, swap, complement in product(range(16),(-1,1),range(2),range(2)):
            perm = [((direction*i+shift)%16)*2+(j^swap) for i in range(16) for j in (0,1)]
            seen = set()
            poly = [1]+[0]*32
            for i in range(32):
                if i in seen:
                    continue
                j,length=i,0
                while j not in seen:
                    seen.add(j)
                    length += 1
                    j=perm[j]
                if complement:
                    if length%2:
                        poly=[0]*33
                        break
                    poly=([0]*(length//2)+[2*k for k in poly])[:33]
                else:
                    poly=[a+b for a,b in zip(poly,[0]*length+poly)]
            total += poly[16]
        self.assertEqual(total,128*4714154)
        self.assertEqual(comb(32,16),601080390)


class Thermal(unittest.TestCase):
    def test_orbit_spectrum(self):
        g = ring(4,LEFT)
        vals = full_spectrum(g)
        betas = [Q(2),Q(11,2)]
        for t, b in zip(betas,pressure(4,LEFT,betas)):
            gap = float(b)-np.log(np.exp(-float(t)*vals).sum())/8
            self.assertTrue(0 <= gap <= 1e-4, gap)

    def test_partition_upper(self):
        for j,r,h in [(Q(5,2),Q(6),Q(4)),(Q(1,10),Q(2,5),Q(0))]:
            g=Graph([1,-1,-1,1],[(0,2,j),(1,3,j),(0,1,r),(2,3,r)],[h]*4)
            z=np.log(np.exp(-full_spectrum(g)).sum())
            val=log_partition([j],[r]*2,h)
            self.assertGreaterEqual(float(val),z-1.e-10)
            self.assertLess(float(val),z+.01)

    def test_large_denominator(self):
        n=2**53+1
        d,a,_=list(matrices([], [1], Q(1,n)))[1]
        self.assertEqual(d,4*n)
        self.assertEqual(int(a[0,0]),-n)
        self.assertEqual(int(a[0,1]),-2*n)

    def test_square_overflow(self):
        with self.assertRaises(OverflowError):
            checked_square(np.array([[1<<32]],dtype=np.uint64),2)

    def test_log2_constant(self):
        self.assertGreater(sum(Q('.693148')**i/factorial(i) for i in range(15)),2)

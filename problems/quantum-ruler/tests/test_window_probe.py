"""Small full Hilbert spaces and set partitions independent of the checker."""
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, cos, exp, pi, sqrt
from unittest import TestCase
from unittest.mock import patch
import numpy as np

from quantum_ruler.window_probe import (_costs, _good, _indices, _potential, _prove,
                                        _psd, _score, window_report)
from tools.cluster import dimers, diluted


def partitions(positions):
    if not positions:
        yield []
        return
    i=positions[0]
    for parts in partitions(positions[1:]):
        yield [(i,),*parts]
        for j in range(len(parts)):
            yield [*parts[:j],(i,)+parts[j],*parts[j+1:]]


def spin_limit(weights):
    """Direct 4 sum_alpha (sum a_i S_i^alpha)^2 on all spins."""
    n=len(weights)
    h=np.zeros((2**n,)*2,complex)
    identity=np.eye(2)
    for s in [np.array([[0.,1.],[1.,0.]]),np.array([[0,-1j],[1j,0]]),np.diag([1.,-1.])]:
        op=np.zeros_like(h)
        for i,x in enumerate(weights):
            z=np.eye(1)
            for j in range(n):
                z=np.kron(z,s if i==j else identity)
            op+=z*x
        h+=op@op
    return np.linalg.eigvalsh(h)[-1]


def singlet():
    """Spin-two singlet of two sublattices, independent of analytic pair values."""
    v=np.zeros([2]*8)
    for bits in product((0,1),repeat=8):
        j=sum(bits[::2])
        if sum(bits)==4:
            v[bits]=(-1)**j/(sqrt(5)*comb(4,j))
    return v


class WindowTests(TestCase):
    def test_exact_partition_envelope(self):
        positions=[0,1,2,3,5,6,9,10]
        weights=[1,4,-7,-5,0,3,-5,2]
        costs=_costs(weights)
        allsets=list(partitions(list(range(len(positions)))))
        self.assertEqual(len(allsets),4140)
        for k,s,r,a in [(4,3,1,[]),(2,2,1,[0,2]),(3,3,2,[1]),(2,1,1,[])]:
            test=dict(count=k,span=s,run=r,anchors=a)
            bad=[True]+[not _good([positions[i] for i in _indices(t)],test)
                        for t in range(1,256)]
            v,opt=_potential(costs,bad)
            _prove(costs,bad,v,opt)
            peak=0
            for parts in allsets:
                keys=[sum(1<<i for i in t) for t in parts]
                if all(bad[t] for t in keys):
                    peak=max(peak,sum(costs[t] for t in keys))
            self.assertEqual(peak,v[-1])

    def test_matrix_ceiling(self):
        rng=np.random.default_rng(731)
        for n in range(1,7):
            for w in [[(-1)**k for k in range(n)],[1]*n]+[rng.integers(-4,5,n).tolist() for j in range(6)]:
                value=spin_limit(w)
                self.assertLessEqual(value,_costs(w)[-1]+1e-9)
                if max(map(abs,w))==1 and 0 not in w and abs(sum(w))<=1:
                    self.assertAlmostEqual(value,_costs(w)[-1])

    def test_diluted_singlet(self):
        v=singlet()
        self.assertAlmostEqual(np.vdot(v,v),1)
        # Direct reductions, partial transposes, Pauli correlations and QFI.
        pos,neg=0,0
        p=16/25
        for i,j in combinations(range(8),2):
            m=np.moveaxis(v,(i,j),(0,1)).reshape(4,-1)
            rho=m@m.T
            mixed=p*rho+(1-p)*np.eye(4)/4
            pt=mixed.reshape(2,2,2,2).transpose(0,3,2,1).reshape(4,4)
            self.assertGreater(np.linalg.eigvalsh(pt)[0],0.009999)
            zz=np.trace(rho@np.diag([1,-1,-1,1]))
            if (i-j)%2:
                self.assertAlmostEqual(zz,-.5)
                neg+=1
            else:
                self.assertAlmostEqual(zz,1/3)
                pos+=1
        self.assertEqual((pos,neg),(12,16))
        p0=(1-p)/256
        factor=p**2/(p+2*p0)
        ex=diluted()
        for m in range(10):
            corr=0
            for i in range(8-m):
                signs=np.indices((2,)*8)
                corr+=np.sum(v*v*(2*signs[i]-1)*(2*signs[i+m]-1))
            l,h=map(Q,ex['moments'][str(2*m)])
            self.assertAlmostEqual(corr*factor/8,float((l+h)/2))
        r=window_report(ex)
        self.assertEqual(r['status'],'excluded')
        self.assertEqual(Q(r['null_upper']),2)
        self.assertLess(Q(r['alternating_box_score_lower']),2)
        self.assertGreater(Q(r['window_score_lower']),Q('2.0214'))
        self.assertLess(Q(r['best_box_score_upper'])-Q(r['window_score_lower']),Q(1,10**9))
        self.assertGreater(Q(r['translated_window_fraction_lower']),Q('0.0083'))

    def test_ring_spectrum(self):
        ex=dimers()
        data=ex["spectrum"]
        t=exp(-1/(.086173333*.3))
        q=(1+t)/(1+3*t)
        for k,row in enumerate(data["observations"],1):
            lo,hi=map(float,row["bounds"])
            actual=q*(1-cos(pi*k/4))/32
            self.assertTrue(lo<actual<hi)
        r=window_report(ex)
        self.assertLess(Q(r['box_score_lower']),Q(r["window_score_lower"]))
        frac=Q(r['translated_window_fraction_lower'])
        self.assertTrue(Q('.4699')<frac<Q('.5'))
        for row in data["observations"]:
            row["bounds"]=[0,1]
        self.assertEqual(window_report(ex)['status'],'unresolved')

    def test_separable_control(self):
        ex=diluted()
        # Product of fully polarized spins, trace averaged.
        ex["moments"]={str(k):(["2/3","2/3"] if k==0 else [0,0]) for k in range(0,20,2)}
        self.assertEqual(window_report(ex)["status"],"unresolved")
        # A state made of matched dimers at stride two. Some pairs but no triples.
        ex["moments"]['0']=[1,1]
        ex["moments"]['2']=["-1/2","-1/2"]
        self.assertEqual(window_report(ex)["status"],"unresolved")
        ex["goal"].update(count=2,span=2)
        self.assertEqual(window_report(ex)["status"],"excluded")

    def test_no_search_and_tamper(self):
        for ex in (dimers(),diluted()):
            r=window_report(ex)
            with patch("quantum_ruler.window_probe.search",side_effect=RuntimeError), \
                 patch("quantum_ruler.window_probe._potential",side_effect=RuntimeError), \
                 patch("quantum_ruler.linear.solve",side_effect=RuntimeError):
                self.assertEqual(window_report(ex,r),r)
                for k in ["table","partition","weights","scaling"]:
                    other=deepcopy(r)
                    other[k][0]=0 if k!="table" else 1
                    with self.assertRaises(ValueError):
                        window_report(ex,other)
                for key in ["score_display","status","null_upper","window_score_lower"]:
                    with self.assertRaises(ValueError):
                        window_report(ex,dict(r,**{key:"hijacked"}))

    def test_exact_psd(self):
        self.assertTrue(_psd([[Q(1),Q(2)],[Q(2),Q(4)]]))
        self.assertFalse(_psd([[Q(1),Q(2)],[Q(2),Q(4)-Q(1,10**36)]]))
        self.assertFalse(_psd([[Q(0),Q(1)],[Q(1),Q(1)]]))

    def test_guards(self):
        for d in [dict(positions=[0,1,1]),dict(positions=[1,2]),dict(columns=True),
                  dict(columns=36),dict(state="bad"),dict(nominal={}),dict(moments={})]:
            with self.assertRaises(ValueError):
                window_report(dict(diluted(),**d))
        ex=diluted()
        for k,bad in [("count",1),("span",20),("run",2),("anchors",[1])]:
            with self.assertRaises(ValueError):
                window_report(dict(ex,goal=dict(ex["goal"],**{k:bad})))
        ex['moments']['2']=[1,1]
        with self.assertRaises(ValueError):
            window_report(ex)

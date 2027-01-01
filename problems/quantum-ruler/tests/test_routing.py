"""Physicality, orientation change, and exact attainable output bounds."""
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations_with_replacement,product
import json
from math import sqrt
from pathlib import Path
import unittest
import numpy as np

from quantum_ruler import routing as r
from quantum_ruler.contracts import analyze_input,verify_input
from tests.test_valence import X,Y,S,D,P0,projector,singlet_edge

MATCH=(((0,1),(2,3)),((0,3),(1,2)),((0,2),(1,3)))
COVERS=(X,Y,D)


class Routing(unittest.TestCase):
    def test_singlet_resolution(self):
        np.testing.assert_allclose(sum(projector(z) for z in COVERS),1.5*P0,atol=1e-14)
        # A triplet on both pairs coupled to total spin one. In the
        # one-down-spin basis it is constant on each pair with opposite signs.
        for i,m in enumerate(MATCH):
            trip=np.zeros(16)
            for k in m[0]:
                trip[1<<(3-k)]=.5
            for k in m[1]:
                trip[1<<(3-k)]=-.5
            for j,edges in enumerate(MATCH):
                one=sum(singlet_edge(*e) for e in edges)-2*projector(COVERS[j])
                np.testing.assert_allclose(one@trip,(i!=j)*trip,atol=1e-13)
                np.testing.assert_allclose(one@P0,0,atol=1e-13)
                np.testing.assert_allclose(one@one,one,atol=1e-13)
                np.testing.assert_allclose(one@np.eye(16)[0],0,atol=1e-13)

    def test_all_quarter_length_boxes(self):
        # For quarter-step side lengths, any minimizing triangle has
        # eighth-step lengths. Enumerate those triangles independently.
        corners=np.array([v for v in product(range(9),repeat=3)
                          if 2*max(v)<=sum(v) and sum(i*i for i in v)<=96])
        choices=list(combinations_with_replacement(range(5),2))
        for block in product(choices,repeat=3):
            lo,hi=np.array(block).T*2
            want=np.any(np.all((corners>=lo)&(corners<=hi),axis=1))
            limits=[(Q(i*i,16),Q(j*j,16)) for i,j in block]
            p=r.table(limits)
            self.assertEqual(p["status"]=="compatible",want,block)
            if not want:
                self.assertIsNone(p["edges"])
                continue
            a=p["construction"]
            if a["form"]=="lower endpoints":
                v=[float(Q(t)) for t in a["values"]]
            else:
                left=float(Q(a["long_squared"]))
                b=float(Q(a["pinned_squared"]))
                by={a["longest"]:left,a["pinned"]:b,a["remaining"]:(sqrt(left)-sqrt(b))**2}
                v=[by[i] for i in r.KEYS]
            self.assertLessEqual(sum(v),1.5+1e-14)
            sides=np.sqrt(v)
            self.assertLessEqual(2*max(sides),sum(sides)+1e-14)
            for (i,j),val in zip(limits,v,strict=True):
                self.assertTrue(float(i)-1e-14<=val<=float(j)+1e-14)

    def test_physical_counterexamples_and_bounds(self):
        rng=np.random.default_rng(894030)
        for _ in range(100):
            s=rng.random()
            d=rng.random()*(1-s)
            t=rng.random()*2*np.pi
            rho=projector(S*sqrt(s)+np.exp(1j*t)*D*sqrt(d))+(1-s-d)*projector(np.eye(16)[0])
            scores=[np.vdot(v,rho@v).real for v in COVERS]
            intervals=[(Q(str(max(0,v-1e-10))),Q(str(min(1,v+1e-10)))) for v in scores]
            table=r.table(intervals)
            self.assertEqual(table["status"],"compatible")
            for i,p in enumerate(scores):
                low=max(0,2*p-1)
                high=max(0,2*p-s-d)
                given=table["edges"][r.KEYS[i]]
                self.assertAlmostEqual(low,float(given["exported_lower"]),8)
                self.assertAlmostEqual(high,float(given["exported_upper"]),8)
                # Reach the upper bound by placing all nonsinglet
                # weight in the one-singlet subspace for this matching.
                one=singlet_edge(*MATCH[i][0])-projector(COVERS[i])
                z=np.linalg.eigh(one)[1][:,-1]
                act=rho+(1-s-d)*(projector(z)-projector(np.eye(16)[0]))
                avg=np.trace(act@sum(singlet_edge(*e) for e in MATCH[i])).real/2
                self.assertAlmostEqual(max(0,2*avg-1),high,12)

    def test_proposed_measurement(self):
        data=json.loads((Path(__file__).resolve().parents[1]/"examples/routing.json").read_text())
        result=analyze_input(data)
        verify_input(data,result)
        self.assertEqual(result["status"],"sides to diagonals")
        self.assertEqual(result["before"]["edges"]["diagonal"]["verdict"],"separable")
        self.assertEqual(result["after"]["edges"]["horizontal"]["verdict"],"separable")
        self.assertEqual(result["after"]["edges"]["diagonal"]["pair_concurrence_lower_each"],"0.1200000000")
        self.assertRaises(ValueError,verify_input,data,None)
        self.assertRaises(ValueError,verify_input,data,{**result,"status":"unresolved"})
        for interval,expect in [([0,1],"unresolved"),([".5",1],"unresolved"),
                                 ([".5000001",1],"sides to diagonals"),([".99",1],"inconsistent")]:
            d=deepcopy(data)
            d["after"]["diagonal"]=interval
            self.assertEqual(analyze_input(d)["status"],expect)
        dd=deepcopy(data)
        dd["before"]["diagonal"]=[-1,0]
        self.assertRaises(ValueError,analyze_input,dd)
        grid=r.design()
        self.assertEqual(grid["grid"][25]["status"],"unresolved")
        self.assertEqual(grid["grid"][26]["status"],"sides to diagonals")
        self.assertEqual(grid["grid"][44]["status"],"inconsistent")

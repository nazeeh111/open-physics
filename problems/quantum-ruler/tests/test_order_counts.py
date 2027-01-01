"""Independent enumeration of allocations, decisions and physical margins."""
from copy import deepcopy
from fractions import Fraction as Q
import json
from math import sqrt,log
from pathlib import Path
from random import Random
from unittest import TestCase

from quantum_ruler import order_counts as c
from quantum_ruler.contracts import analyze_input, verify_input
from quantum_ruler.order import first


class CountTest(TestCase):
    def test_minimum_allocation(self):
        p=c.plan()
        self.assertEqual(p["trials"],[5641,8746,6031])
        self.assertTrue(p["optimality_proven_across_slopes"])
        self.assertEqual(p["initial_necessary_all_slopes"],14387)
        self.assertEqual(p["total_if_all_equal"],22587)
        self.assertEqual(p["total"],20418)
        # Brute force the total on each side of the integer threshold.
        r=.915
        a=sqrt(log(100)/2)+sqrt(log(125)/2)
        def check(x,y):
            for b,d,t in [(1,0,.5),(0,1,.5),(3-2*r,4-2/r,2),(4-2*r,3-2/r,2)]:
                gap=b*.78+d*.66-.99*t-.01795*(b+d)
                if gap<a*sqrt(b*b/x+d*d/y):
                    return False
            return True
        yes=[x for x in range(1,14387) if check(x,14387-x)]
        self.assertEqual(yes,list(range(5613,5670)))
        self.assertFalse(any(check(x,14386-x) for x in range(1,14386)))
        self.assertFalse(check(7528,7528))
        self.assertTrue(check(7529,7529))
        self.assertGreater(a/sqrt(6030),.80-.99*.75-.01795)
        self.assertLess(a/sqrt(6031),.80-.99*.75-.01795)

    def test_symmetric_targets(self):
        result=c.plan((Q(".74"),Q(".74"),Q(".80")),(Q(1),*c.DEFAULT[1:]))
        self.assertEqual(result["trials"],[1361,1361,6031])
        self.assertTrue(result["optimality_proven_across_slopes"])
        self.assertEqual(result["initial_necessary_all_slopes"],2722)
        k=sqrt(log(100)/2)+sqrt(log(125)/2)
        self.assertAlmostEqual(10*(k/(3*(.74-.01795)-2*.99))**2,2721.982128,5)
        for n in range(68,75):
            targets=(Q(n,100),Q(n,100),Q(".8"))
            for r in (Q(".85"),Q(".95"),Q(1),Q("1.05"),Q("1.15")):
                p=c.plan(targets,(r,*c.DEFAULT[1:]))
                if p["trials"]:
                    self.assertGreaterEqual(sum(p["trials"][:2]),p["initial_necessary_all_slopes"])

    def test_interval_and_discriminants(self):
        rng=Random(4674)
        for _ in range(240):
            total=rng.randrange(2,70)
            req=[(Q(rng.randint(0,3*total),8),Q(rng.randint(0,3*total),8)) for _ in range(2)]
            actual=c._split(total,req)
            exact=[j for j in range(1,total) if all(a/j+b/(total-j)<=1 for a,b in req)]
            self.assertEqual(exact,list(range(actual[0],actual[1]+1)) if actual else [])
        for n in range(1,7):
            req=[(Q(n,2),Q(n,2))]
            self.assertEqual(c._split(2*n,req),(n,n))
            self.assertIsNone(c._split(2*n-1,req))

    def test_count_boundaries(self):
        p=Path(__file__).resolve().parents[1]/"examples/order-counts.json"
        d=json.loads(p.read_text())
        out=analyze_input(d)
        verify_input(d,out)
        self.assertEqual(out["status"],"strict reversal")
        self.assertEqual(out["trials"],c.plan()["trials"])
        self.assertRaises(ValueError,verify_input,d,None)
        altered=deepcopy(out)
        altered["checks"][3]["passed"]=1
        self.assertRaises(ValueError,verify_input,d,altered)
        for i,(key,k) in enumerate(zip(c.LABELS,[4214,5586,4705],strict=True)):
            e=deepcopy(d)
            e[key]["joint"]=k
            self.assertEqual(analyze_input(e)["status"],"strict reversal")
            e[key]["joint"]-=1
            self.assertEqual(analyze_input(e)["status"],"unresolved")
            for bad in (False,1.2,-1,out["trials"][i]+1):
                e[key]["joint"]=bad
                self.assertRaises(ValueError,analyze_input,e)
        self.assertEqual(c.readout(out["trials"],out["trials"])["status"],"check calibration")
        self.assertEqual(c.readout([0,0,0],out["trials"])["status"],"unresolved")
        self.assertRaises(ValueError,analyze_input,{**d,"tangent":"2/3"})
        self.assertRaises(ValueError,analyze_input,{**d,"miss_risk":1})
        self.assertRaises(ValueError,analyze_input,{**d,"decision_risk":0})
        self.assertRaises(ValueError,analyze_input,{**d,"false_positive":"1"})

    def test_tangent_signs(self):
        # A complete pointwise implication test on rational probes. Do not
        # sort the input before computing the two linear scores.
        for t in (Q(7,10),Q(183,200),Q(1),Q(10,7)):
            for m in range(21,41):
                for n in range(21,41):
                    p,q=Q(m,40),Q(n,40)
                    small=min(3*p+4*q,4*p+3*q)-2*t*p-2*q/t
                    if small>2:
                        self.assertIn(first(p,q)["status"],("sides stronger","inconsistent"))
        self.assertEqual(c.plan(tuple(map(Q,(".6",".52",".8"))))["status"],"target misses a score")
        self.assertEqual(c.plan(tuple(map(Q,(".9",".92",".8"))))["status"],"incompatible targets")
        self.assertFalse(c.plan(config=(Q(1),*c.DEFAULT[1:]))["optimality_proven_across_slopes"])
        self.assertIsNone(c.plan(tuple(map(Q,(".78",".66",".74"))))["trials"])

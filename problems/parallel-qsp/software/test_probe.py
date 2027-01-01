"""Regression and adversarial tests. No external numerical packages."""
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
from unittest import TestCase, main

import json
import probe_check as C
import probe_split as S
from probe_bracket import bracket, replay
from probe_filters import CENTER, input_for
from probe_error import SCALE, bias, exponential, tail


class TestProbes(TestCase):
    def setUp(self):
        self.points = (-CENTER,CENTER)

    def test_methods(self):
        for moved,method in [(False,"product"),(True,"remainders")]:
            doc = input_for(7,moved)
            proof,result = S.propose(doc,self.points,4,5)
            self.assertEqual(proof["method"],method)
            self.assertEqual(result,C.verify(doc,proof))
            self.assertEqual((result["degree_in_cover"],result["intervals"]),(10,12))
            if moved:
                proof["method"]="product"
                with self.assertRaisesRegex(ValueError,"gap"):
                    C.verify(doc,proof)
            else:
                proof["method"]="remainders"
                self.assertEqual(C.verify(doc,proof),result)

    def test_corruption(self):
        doc = input_for(7,True)
        x,price = S.propose(doc,self.points,4,5)
        for key,value in (("power",True),("base","399/100"),("input","wrong"),
                          ("packets",[7,7,13]),("points",["-3/4","2/3"]),
                          ("method","floating"),("format","old"),("junk",0)):
            with self.subTest(key=key),self.assertRaises(ValueError):
                C.verify(doc,dict(x,**{key:value}))
        for key,value in (("scores",True),("scores",3),("take",13),("take",True)):
            y = deepcopy(x)
            y[key][0]=value
            with self.subTest(key=key,value=value),self.assertRaises(ValueError):
                C.verify(doc,y)
        altered = deepcopy(doc)
        altered["types"][2][1] = 0
        with self.assertRaises(ValueError):
            C.verify(altered,x)
        # Give the new document the correct digest as well.
        changed = dict(x,input=C.fingerprint(altered))
        with self.assertRaises(ValueError):
            C.verify(altered,changed)
        self.assertGreater(price["squared"],1)

    def test_continuous(self):
        # A quadratic with a narrow negative interval cannot pass merely
        # because several grid points give positive values.
        r = Q(17,41)
        for eps in [Q(-1,10**6), Q(-1,10**18)]:
            with self.assertRaises(ValueError):
                C.cover([r*r+eps,-2*r,Q(1)],Q(-1),Q(1))
        self.assertEqual(C.cover([Q(0),Q(0),Q(1)],Q(-1),Q(1)),2)
        self.assertGreater(C.cover([r*r+Q(1,1000),-2*r,Q(1)],Q(-1),Q(1)),1)
        with self.assertRaises(ValueError):
            C.envelope([(Q(0),Q(1),2)],[2],1,Q(0),Q(3,4),Q(1))

    def test_resume(self):
        doc = input_for(7)
        with TemporaryDirectory() as folder:
            path=Path(folder)/"proof.json"
            result = S.publish(doc,path,self.points,4,5)
            data = path.read_bytes()
            with self.assertRaises(FileExistsError):
                S.publish(doc,path,self.points,4,5)
            self.assertEqual(result,S.publish(doc,path,self.points,4,5,resume=True))
            with self.assertRaises(ValueError):
                S.publish(doc,path,self.points,4,3,resume=True)
            with self.assertRaises(ValueError):
                S.publish(input_for(7,True),path,self.points,4,5,resume=True)
            self.assertEqual(data,path.read_bytes())
            path.write_text('{"take":[],"take":[1]}')
            with self.assertRaisesRegex(ValueError,"duplicate"):
                S.publish(doc,path,self.points,4,5,resume=True)
            self.assertEqual(list(Path(folder).iterdir()),[path])

    def test_even_cardinality(self):
        # These scores sum to zero, but the true lattice step is four.
        b = Q(5,4)
        types = []
        for w,m in [(-3,1),(1,3)]:
            r = b**w
            a = (1-r)/(1+r)
            types.append([str(a),str(1-a*a),m])
        doc = {"k":2,"types":types}
        proof,res = S.propose(doc,(-1,1),b,1,[-3,1])
        self.assertEqual(res["squared"],b*b)
        self.assertEqual(C.threshold([1,3],proof["scores"]),2)
        self.assertEqual(C.verify(doc,proof),res)

    def test_inconclusive(self):
        with self.assertRaises(S.Inconclusive):
            S.propose({"k":2,"types":[[1,0,1],[-1,0,1]]},(-1,1),4,1)
        with self.assertRaises(S.Inconclusive):
            S.propose({"k":2,"types":[[0,1,2]]},self.points,4,1)
        with self.assertRaises(ValueError):
            C.inventory({"k":2,"types":[[0,0,3]]})
        self.assertIsNone(S.complete([(1,1),(3,2)],1,0))
        self.assertEqual(S.complete([(2,1),(2,2)],2,4),[1,1])
        with self.assertRaises(S.Inconclusive):
            S.complete([(1,3),(2,3),(3,3)],2,4,1)

    def test_all_subsets(self):
        rng = Random(202601)
        for n in (2,4,6,8,10):
            for z in range(7):
                b = Q(5+z,3)
                d = 1+z
                ratios = [Q(rng.randrange(1,21),rng.randrange(1,21)) for _ in range(n)]
                scores = [rng.randrange(-10,12) for _ in ratios] if z else [-3]*n
                rows = [(a,j,1) for a,j in zip(ratios,scores)]
                t = C.threshold([1]*n,scores)
                focus = []
                offers = []
                for k in range(n+1):
                    for w in combinations(range(n),k):
                        score = sum(scores[j] for j in w)
                        r = prod((ratios[j] for j in w),start=Q(1))
                        offers.append(r*b**(-((score-t)//d)))
                        if k==n//2:
                            focus.append(max(r,prod(ratios)/r))
                v = C.remainder_floor(rows,b,d,t)
                self.assertEqual(v,min(offers))
                self.assertLessEqual(v,min(focus))
                self.assertGreaterEqual(v**d,b**t*prod(min(Q(1),r**d/b**j) for r,j,_ in rows))
        self.assertEqual(C.remainder_floor([(Q(3,2),1,2)],Q(4),2,1),Q(3,2))

    def test_approximation(self):
        rng = Random(8001)
        for n in (2,4,6,8):
            for _ in range(6):
                r = [str(Q(rng.randrange(1,22),rng.randrange(1,20))) for j in range(n)]
                d = Q(1,4)
                result = bracket(r,d)
                lo,hi = replay(r,d,result)
                vals = [Q(x) for x in r]
                exact = min(max(x,prod(vals)/x) for x in map(prod,combinations(vals,n//2)))
                self.assertLessEqual(lo,exact)
                self.assertLessEqual(exact,hi)
                self.assertLessEqual(hi,(1+d)*lo)
                result["lower"] *= 2
                with self.assertRaises(ValueError):
                    replay(r,d,result)
        self.assertEqual(bracket([1]*10)["lower"],1)
        with self.assertRaises(ValueError):
            bracket([1,2,4,8],limit=2)

    def test_bracket_shapes(self):
        bad = {"scores":{0:1,1:0,2:0,3:2},"indices":[0,3],"lower":100,"upper":100}
        with self.assertRaises(ValueError):
            replay([10,1,1,10],Q(1,10),bad)
        for malformed in ["12",{"1":10,"2":40}]:
            with self.assertRaises(ValueError):
                bracket(malformed)
            with self.assertRaises(ValueError):
                replay(malformed,Q(1,10),bad)
        for r in [[10,1,1,10],[1,2]]:
            result = bracket(r)
            good = json.loads(json.dumps(result,default=str))
            self.assertEqual(replay(r,Q(1,10),good),(max(r),max(r)))
            with self.assertRaises(ValueError):
                replay(r,Q(1,10),dict(good,indices={0:1}))
            with self.assertRaises(ValueError):
                replay(r,Q(1,10),dict(good,upper=float(max(r))))

    def test_exact_bernstein_inputs(self):
        for t in (int,Q):
            with self.assertRaises(ValueError):
                C.cover([t(2**53),t(-(2**53+1))],t(0),t(1))
        with self.assertRaises(ValueError):
            C.cover([0.0,1],0,1)
        self.assertEqual(C.cover([2**53,-2**53],0,1),1)

    def test_neutral_nonzero_remainder(self):
        doc={"k":2,"types":[["-1/3","8/9",2],["1/3","8/9",2]]}
        proof,result=S.propose(doc,(-1,1),4,2)
        self.assertEqual(proof["scores"],[1,-1])
        self.assertEqual(proof["take"],[1,1])
        self.assertEqual(proof["method"],"product")
        self.assertEqual(result["squared"],1)
        self.assertEqual(C.verify(doc,proof),result)

    def test_error(self):
        self.assertEqual(exponential(0,0),(SCALE,SCALE))
        l,h = exponential(SCALE,SCALE)
        self.assertTrue(Q(367879,10**6)<Q(l,SCALE)<=Q(h,SCALE)<Q(367880,10**6))
        lo,hi,w,calls = bias([Q(1,4)]*7)
        self.assertTrue(0<lo<hi<1 and -1<=w<=Q(7,9) and calls>2)
        self.assertLessEqual(hi-lo,Q(1,10**7))
        self.assertLess(tail(7),Q(1,10**7))


if __name__ == "__main__":
    main()

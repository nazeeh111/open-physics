"""Independent low-degree optima, interval checks and adversarial replays."""
from copy import deepcopy
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
import unittest

from countcuts import Search, candidate, run, start
from countcuts_batch import original, overlap
from countcuts_check import Reader, binary_log, possible, verify
from profiles import solve
from profiles_check import check, parse
from verify import read


class CountCuts(unittest.TestCase):
    def test_integer_logs(self):
        rng = Random(512)
        with localcontext() as ctx:
            ctx.prec = 125
            for p in (1,8,47,126,232):
                scale = (1 << p)/Decimal(2).ln()
                for exponent in (0,1,5,32,500,2001):
                    v = 1 << exponent
                    self.assertEqual(binary_log(v,p),exponent << p)
                    for t in (v+1,v+rng.randrange(v),2*v-1):
                        a = binary_log(t,p)
                        if p<=8:
                            value = t**(1 << p)
                            self.assertLessEqual(1 << a,value)
                            self.assertLess(value,1 << (a+2))
                            continue
                        if t & (t-1)==0:
                            self.assertEqual(a,(t.bit_length()-1) << p)
                            continue
                        if exponent>p+3 and t==v+1:
                            # log2(1+2^-exponent) < 2^(1-exponent).
                            self.assertIn(a,[(exponent << p)-1,exponent << p])
                            continue
                        y = scale*Decimal(t).ln()
                        self.assertLessEqual(a,y)
                        self.assertLess(y,a+2)
        with self.assertRaises(ValueError):
            binary_log(0,32)

    def test_boxes(self):
        rng = Random(514)
        for m in ((1,2),(2,1,3),(2,2,1,3),(3,3,3,1,2)):
            d = sum(m)//2
            all_u = [u for u in product(*(range(v+1) for v in m)) if sum(u)==d]
            for _ in range(130):
                box = []
                for a,b in [(-m[1],m[0])]+[(0,t) for t in m[2:]]:
                    box.append(tuple(sorted([rng.randint(a,b),rng.randint(a,b)])))
                valid = [u for u in all_u if all(a<=t<=b for (a,b),t in
                         zip(box,(u[0]-u[1],*u[2:])))]
                trial = candidate(box,m,d)
                self.assertEqual(possible(box,m,d),bool(valid))
                self.assertTrue(trial in valid if valid else trial is None)

    def test_inactive_endpoint(self):
        r = [[1,0,1],[-1,0,1]]
        rd = Reader(parse(r),48)
        lo,hi = rd.enclose((1,0))
        # At -1 the first quadratic is four and the unused one vanishes.
        self.assertLessEqual(lo, (2+2*(rd.B.bit_length()-1)) << 48)
        self.assertGreaterEqual(hi,(2+2*(rd.B.bit_length()-1)) << 48)
        doc = start(r)
        run(doc,r,36)
        ans = verify(doc,r,36,True,True)
        self.assertLessEqual(ans["log2_squared"][0],4 << ans["precision"])
        self.assertGreaterEqual(ans["log2_squared"][1],4 << ans["precision"])

    def test_caps_and_crosscheck(self):
        for r in ([[0,0,2],[1,0,2]],
                  [[-1,0,3],[1,0,2],[0,0,4]],
                  [["-4/5","1/50",3],["4/5","1/50",4],[0,0,1]],
                  [[2,0,10],["22/9",0,11],[-2,0,19]]):
            doc = start(r)
            new = run(doc,r,36)
            self.assertFalse(new["frontier"])
            self.assertTrue(new["exact"])
            old = check(solve(r,2,42),r,2,42)
            self.assertTrue(old["exact"])
            with localcontext() as c:
                c.prec = 60
                def log(v):
                    return (Decimal(v.numerator)/Decimal(v.denominator)).ln()/Decimal(2).ln()
                left,right = new["log2_squared"]
                self.assertLessEqual(Decimal(left)/(1 << new["precision"]),log(old["squared"][1]))
                self.assertGreaterEqual(Decimal(right)/(1 << new["precision"]),log(old["squared"][0]))
            if len(r)==3 and r[0][0]==2:
                self.assertIn(doc["best"],([0,11,9],[10,0,10]))

    def test_resume_and_malformed(self):
        items = [[-1,0,101],[1,0,101],[0,0,101]]
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"proof.json"
            doc = start(items)
            part = run(doc,items,36,3,path)
            self.assertTrue(part["frontier"])
            self.assertFalse(part["exact"])
            with self.assertRaises(ValueError):
                verify(read(path),items,36,True)
            run(read(path),items,36,-1,path)
            doc = read(path)
            verify(doc,items,36,True,True)
        self.assertEqual(doc["best"],[50,50,51])
        for key, value in (("best",[50,50,52]), ("precision",4),
                           ("actions",[["equal"]]), ("actions",[["empty"]]),
                           ("actions",[["leaf"]]), ("actions",[["cut",0,0,False]]),
                           ("actions",[["cut",1,1,False]]),
                           ("actions",[["split",0,101]]),
                           ("actions",doc["actions"]+[["leaf"]])):
            with self.assertRaises(ValueError):
                verify(dict(doc,**{key:value}),items,36,True,True)
        with self.assertRaises(ValueError):
            verify(doc,items,35)
        with self.assertRaises(ValueError):
            verify(doc,[[0,0,101],[1,0,101],[-1,0,101]],36)
        altered = deepcopy(doc)
        t = next(row for row in altered["actions"] if row[0]=="cut")
        t[1] = 1 << 300
        with self.assertRaises(ValueError):
            verify(altered,items,36,True)

    def test_single_pair_resume(self):
        items = [[1,0,2],["-1/2",0,2]]
        doc = start(items,gap=4,precision=16)
        doc["actions"] = [["split",0,-2],["cut",1073741824,-2147483648,False]]
        self.assertTrue(verify(doc,items,4)["frontier"])
        trial = Search(deepcopy(doc))
        self.assertIn((1073741824,-2147483648,False),trial.rows)
        self.assertNotIn((1073741824,-2147483648,True),trial.rows)
        run(doc,items,4)
        self.assertTrue(verify(doc,items,4,True,True)["exact"])

    def test_input_and_overlap(self):
        items = [[-1,0,3],[1,0,3],[0,0,3]]
        with TemporaryDirectory() as tmp:
            f = Path(tmp)/"types.json"
            f.write_text('[[-1,0,3],[true,0,3],[0,0,3]]')
            with self.assertRaises(ValueError):
                original(f,items)
        v = 4 << 400
        for t in (v-1,v,v+1):
            ans = dict(log2_squared=(t,t),precision=400)
            self.assertEqual(overlap((Fraction(16),Fraction(16)),ans),t==v)

    def test_every_corner(self):
        items = [[-1,0,3],[1,0,4],[0,0,3],["1/3","1/6",4]]
        rd = Reader(parse(items),34)
        box = [(-3,2),(1,3),(0,3)]
        x,y = rd.B//5,-rd.B//7
        for avg in (True,False):
            cert = rd.cut(box,x,y,avg)
            vals = []
            for v in product(*(range(a,b+1) for a,b in box)):
                rest = v[1:]
                h = rd.n//2-sum(rest)
                u = (Fraction(h+v[0],2),Fraction(h-v[0],2),*rest)
                pts = [(x,y),(-x,-y)] if avg else [(x,y)]
                vals.append(sum(i*l+(m-i)*r for a,b in pts
                                for i,m,l,r in zip(u,rd.m,rd.values(a),rd.values(b)))/len(pts))
            self.assertEqual(cert,int(min(vals)//1))


if __name__=="__main__":
    unittest.main()

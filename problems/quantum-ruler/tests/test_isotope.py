"""Physical cross-checks independent of the lattice search and inverse matrices."""
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path
import unittest

import numpy as np

from quantum_ruler import isotope as iso, lattice as lat, network as net
from quantum_ruler.contracts import analyze_input, verify_input
from quantum_ruler.extent import width_square
from quantum_ruler.geometry import DATA
from tests.test_lattice import cubic_sites, frequency, independent_fit
from tests.test_network import triple


ALL=list(range(1,29))
EXAMPLES=Path(__file__).resolve().parents[1]/"examples"


def nitrogen_rows(single=False):
    return {str(i)+"-28":mean for i,m,p,mean in iso.OBS["links"]
            if ("-" in (m,p))==single}


def coordinates(row):
    return [tuple(row[i-1]) for i in iso.CORE]


def delta(u,v):
    return tuple(a-b for a,b in zip(u,v,strict=True))


class Isotopes(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.doc=iso.proof()
        cls.carbon=net.complete(lat.CAL)["frequencies"]
        cls.checks=json.loads((DATA/"withheld.json").read_text())

    def test_data_and_registration(self):
        self.assertTrue(iso.verified_labels())
        self.assertEqual(iso.CORE,(19,18,6,28,9,12))
        self.assertEqual(len(nitrogen_rows()),5)
        self.assertEqual(len(nitrogen_rows(True)),7)
        self.assertEqual(nitrogen_rows()["9-28"],"3.24(3)")
        self.assertEqual(nitrogen_rows(True)["18-28"],"1.49(4)")
        self.assertEqual([iso.fidelity(i) for i in (5,6,7)],list(map(Q,(".782",".671",".569"))))
        self.assertRaises(ValueError,iso.fidelity,True)
        self.assertRaises(ValueError,iso.profile,"rounded")
        self.assertRaises(ValueError,iso.constraints,"single--1")

    def test_unbounded_shifts_admit_a_line(self):
        points=[[2*i,-2*i,0] for i in range(28)]
        self.assertTrue(iso.check(points,{}))
        self.assertEqual(triple(*coordinates(points)[:4]),0)
        self.assertRaises(ValueError,iso.check,points,iso.constraints("wide"))

    def test_all_complete_witnesses(self):
        for name,n,fixed,nq in [("main",27,23,15),("wide",176,71,14),
                                ("single-1",30,9,15),("single-0.55",4,4,15)]:
            r=self.doc["cases"][name]
            self.assertEqual((r["distinct"],len(r["fixed_scale_indices"]),r["nonflat_quartets"]),(n,fixed,nq))
            self.assertEqual(len(set(iso.project(r))),n)
            self.assertEqual(iso.project(r),sorted(iso.project(r)))
            self.assertEqual(r["pair_count"],120 if name.startswith("single") else 113)
            self.assertEqual(r["rigid_triangle_signatures"],[[[115,289],[59,169],[40,16]]])
            a,b=iso.constraints(name),iso.constraints(name,common=True)
            for k,row in enumerate(r["witnesses"]):
                c=(5355,5355) if k in r["fixed_scale_indices"] else (5340,5370)
                u=(1540,1540) if k in r["fixed_scale_indices"] else (1525,1555)
                self.assertTrue(iso.check(row,a if u[0]!=1540 else b))
                self.assertTrue(independent_fit(ALL,self.carbon,row,.55,0 if name=="main" else 1.5,c))
                self.assertTrue(independent_fit(ALL,nitrogen_rows(),row,.55,1.5,u))
                if name.startswith("single"):
                    self.assertTrue(independent_fit(ALL,nitrogen_rows(True),row,float(name.split("-")[1]),1.5,u))
                v=[x+(1 if x%2==0 else -1) for x in row[-1]]
                self.assertNotIn(v,row)
        bad=deepcopy(self.doc["cases"]["wide"]["witnesses"][0])
        bad[27]=bad[9]
        self.assertRaises(ValueError,iso.check,bad,iso.constraints("wide"))
        bad[-1]=[1,1,1.0]
        self.assertRaises(ValueError,iso.check,bad,{})
        bad[-1]=[1,1,1]
        self.assertRaises(ValueError,iso.check,bad,{})

    def test_width_and_inverse_field(self):
        for name,det,w in [("main",32,["0.01604128","0.23602382","0.57764263"]),
                           ("wide",4,["0.00104790","0.11133187","0.35445582"]),
                           ("single-1",48,["0.02203716","0.37402578","0.54518433"]),
                           ("single-0.55",48,["0.02203716","0.42605185","0.57764263"])]:
            r=self.doc["cases"][name]
            rows=iso.project(r)
            self.assertEqual([s["width"]["lower_nm"] for s in r["registers"]],w)
            self.assertEqual(min(abs(triple(*p[:4])) for p in rows),det)
            self.assertEqual(det,r["tetrahedron"]["abs_det_min_steps"])
            self.assertEqual(iso.summary(rows)["tetrahedron"],r["tetrahedron"])
            for s in r["registers"]:
                for key in ("width","diameter"):
                    z=s[key]
                    t=rows[z["example"]][:len(s["sites"])]
                    if key=="width":
                        exact=width_square({str(i):[(Q(x),Q(x)) for x in p] for i,p in enumerate(t)})[0]
                    else:
                        exact=max(sum(x*x for x in delta(a,b)) for a,b in combinations(t,2))
                    self.assertEqual(exact,Q(z["squared_steps"]))
                    self.assertLessEqual(Q(z["lower_nm"])**2,exact*Q(".0891")**2)
                    self.assertGreater((Q(z["lower_nm"])+Q("1e-8"))**2,exact*Q(".0891")**2)
            costs=[]
            for row in rows:
                g=np.array(row[:4])
                m=np.column_stack((np.ones(4),g))
                sol=np.linalg.solve(m,np.array(iso.PATTERNS).T/2)
                d,slopes=iso.tetra(row[:4])
                self.assertEqual(abs(d),abs(triple(*row[:4])))
                np.testing.assert_allclose(sol[1:].T,np.array(slopes,float),rtol=1e-10,atol=1e-10)
                costs.append(np.linalg.norm(sol[1:],axis=0)/.0891)
            for x,b in zip(np.max(costs,axis=0),r["tetrahedron"]["patterns"],strict=True):
                self.assertAlmostEqual(float(b["gradient_upper_per_nm"]),x,6)
            for test in r["quartets"]:
                ids=[iso.CORE.index(i) for i in test["sites"]]
                nonflat=all(triple(*(p[i] for i in ids)) for p in rows)
                self.assertEqual(nonflat,test["nonflat"])
        planar=[0,0,0],[1,1,0],[1,0,0],[0,1,0]
        self.assertEqual(iso.tetra(planar),(0,[]))

    def test_one_corruption_control(self):
        c=self.doc["controls"]
        self.assertEqual(c["old_planes"],8)
        a,b=c["carbon_positions"]
        self.assertEqual([a,b],[[0,2,-6],[2,4,-14]])
        # Radius bound uses |3 cos^2 - 1| <= 2. Even at the larger
        # debit, every vector has length < 9 in lattice steps.
        self.assertLess(2*1555/9**3,6.64-.2346-.742)
        vecs=list(cubic_sites(9))
        def feasible(debit):
            allowed=[v for v in vecs if frequency(v,1555)>=6.64-.2346-debit
                                      and frequency(v,1525)<=6.64+.2346+debit]
            shifted=[delta(v,delta(b,a)) for v in allowed]
            return [(frequency(v,1525),frequency(v,1555)) for v in shifted if any(v)]
        readings=feasible(.55)
        self.assertEqual(len(readings),21)
        self.assertTrue(all(h<2.009153 or l>4.105011 for l,h in readings))
        for debit,want in ((.741411780,False),(.741411781,True)):
            self.assertEqual(any(l<=3.24+.1236+debit and h>=3.24-.1236-debit for l,h in feasible(debit)),want)
        pts=c["high_drift_witness"]
        self.assertTrue(independent_fit(ALL,{k:v for k,v in self.carbon.items() if k!="9-12"},pts,.55,1.5))
        self.assertTrue(independent_fit(ALL,{k:v for k,v in nitrogen_rows().items() if k in ("6-28","9-28")},
                                       pts,.741411781,1.5,(1525,1555)))
        self.assertTrue(all(triple(*q)==0 for q in combinations(
            [pts[i-1] for i in (19,18,6,9,12)],4)))

    def test_repeat_intersection(self):
        for name,idx in [("nitrogen",[44,45,46,47]),("resolve",[46])]:
            data=json.loads((EXAMPLES/(name+".json")).read_text())
            r=analyze_input(data)
            verify_input(data,r)
            self.assertEqual(r["witness_indices"],idx)
            self.assertEqual(r["after"],len(idx))
            self.assertNotIn("genuine_weight_lower",r["geometry"]["registers"][0])
            self.assertRaises(ValueError,verify_input,data,{**r,"after":True})
            self.assertRaises(ValueError,verify_input,data,None)
        for j,count in enumerate([12,5]):
            self.assertEqual(analyze_input({**data,"records":[data["records"][j]]})["after"],count)
        def put(i,x,y):
            return {**data,"records":[{"carbon":i,"true_Hz":[x,y]}]}
        self.assertEqual(analyze_input(put(9,"3.60","3.62"))["after"],176)
        self.assertEqual(analyze_input(put(9,"3.20","3.40"))["status"],"inconsistent")
        self.assertIsNone(analyze_input(put(9,"3.20","3.40"))["geometry"])
        self.assertEqual(analyze_input(put(12,0,0))["after"],11)
        conflict=put(9,"3.20","3.40")["records"]+put(18,-1,0)["records"]
        for records in (conflict,list(reversed(conflict))):
            self.assertRaises(ValueError,analyze_input,{**data,"records":records})
        for bad in [put(28,0,1),put(5,0,1),put(True,0,1),put(9,-1,0),put(9,2,1),put(9,0.1,"1"),
                    {**data,"records":data["records"]*2},{**data,"profile":"single-1"}]:
            self.assertRaises(ValueError,analyze_input,bad)

    def test_independent_predictions(self):
        self.assertEqual(self.checks["proof_sha256"],iso.file_digest("isotope_proof.json"))
        for k,n,j in [("1",176,1),("2",176,1),("6",1332,9),("9",349,6)]:
            r=self.checks["cases"][k]
            self.assertEqual(sum(x["distinct"] for x in r["predictions"]),n)
            self.assertEqual(len(r["predictions"]),j)
            for t in r["predictions"]:
                row=t["example"]
                self.assertTrue(independent_fit(ALL,self.carbon,row,.55,1.5))
                self.assertTrue(independent_fit(ALL,{i:v for i,v in nitrogen_rows().items() if i!=k+'-28'},
                                              row,.55,1.5,(1525,1555)))
                v=delta(row[int(k)-1],row[-1])
                l,h=t["bands"][0]["outer_Hz"]
                self.assertAlmostEqual(float(l),frequency(v,1525),8)
                self.assertAlmostEqual(float(h),frequency(v,1555),8)
        check=self.checks["calibration"]
        witness=self.doc["cases"]["wide"]["witnesses"][check["wide_witness_index"]]
        self.assertTrue(independent_fit(ALL,self.carbon,witness,.55,1.5,(5355,5355)))
        self.assertTrue(independent_fit(ALL,nitrogen_rows(),witness,.2532550739,1.5,(1525,1525)))
        self.assertFalse(independent_fit(ALL,nitrogen_rows(),witness,.2532550738,1.5,(1525,1525)))

    def test_pair_minimality(self):
        good=[]
        pairs=set()
        for row in self.checks["two_contact_designs"]:
            i,j=row["contacts"]
            pairs.add((i,j))
            p=row["example"]
            self.assertTrue(independent_fit(ALL,self.carbon,p,.55,1.5))
            cs={k:v for k,v in nitrogen_rows().items() if int(k.split("-")[0]) in (i,j)}
            self.assertEqual(len(cs),2)
            self.assertTrue(independent_fit(ALL,cs,p,.55,1.5,(1525,1555)))
            quartet=coordinates(p)[:4]
            self.assertEqual(triple(*quartet)==0,row["flat_admitted"])
            if not row["flat_admitted"]:
                good.append((i,j))
                w=width_square({str(k):[(Q(x),Q(x)) for x in s] for k,s in enumerate(quartet)})[0]
                self.assertEqual(w,Q(row["minimum_width_squared_steps"]))
                self.assertEqual(row["distinct"],789)
        self.assertEqual(pairs,set(combinations((1,2,6,9,13),2)))
        self.assertEqual(good,[(6,9)])
        both=self.checks["paired_control"]["predictions"]
        self.assertEqual(len(both),3)
        self.assertEqual(sorted(z["distinct"] for z in both),[176,200,239])

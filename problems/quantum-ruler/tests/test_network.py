"""Diamond resonance network. Check both positive evidence and counterexamples."""
import json
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import unittest

from quantum_ruler import lattice as lat, network as net
from quantum_ruler.geometry import DATA
from quantum_ruler.extent import width_square
from tests.test_lattice import independent_fit


def triple(p,q,r,t):
    a,b,c=(x-y for x,y in zip(q,p))
    i,j,k=(x-y for x,y in zip(r,p))
    u,v,w=(x-y for x,y in zip(t,p))
    return a*(j*w-k*v)+b*(k*u-i*w)+c*(i*v-j*u)


def validate_graph(case,raw,scale):
    """Independent union of all stored readings on a given set of sites."""
    pool={**lat.CAL["frequencies"],**lat.CAL["auxiliary"]["frequencies"],**lat.CAL["remaining"]}
    readings={k:v for k,v in pool.items() if set(map(int,k.split('-')))<=set(raw["order"])}
    case.assertEqual(len(readings),raw["count_readings"])
    for name in ("width","diameter"):
        r=raw[name]
        pts=r["witness"]
        case.assertTrue(independent_fit(raw["order"],readings,pts,.55,scale))
        common=independent_fit(raw["order"],readings,pts,.55,scale,(5355,5355))
        case.assertEqual(common,r["this_witness_allows_5355"])
        group={str(i):pts[raw["order"].index(i)] for i in [9,18,12,19,6] if i in raw["order"]}
        delta=max(sum((u-v)**2 for u,v in zip(a,b)) for a,b in combinations(group.values(),2))
        w=width_square({k:[(Q(x),Q(x)) for x in p] for k,p in group.items()})[0]
        case.assertGreater(w,0)
        case.assertEqual(Q(r["minimum_squared_steps"]),w if name=="width" else delta)
        for metric,want in [("width",w),("diameter",delta)]:
            lower=Q(raw[metric]["lower_nm"])
            case.assertLessEqual(lower**2,Q(".0891")**2*want)
            if metric==name:
                case.assertLess(Q(".0891")**2*want,(lower+Q("1e-8"))**2)


class Network(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.doc=json.loads((DATA/"embedding.json").read_text())
        cls.regular=cls.doc["network"]
        cls.wide=cls.doc["extra_rounding"]["network"]
        cls.model=net.complete(lat.CAL)

    def test_counts_and_joins(self):
        s=self.model
        self.assertEqual(len(s["frequencies"]),108)
        self.assertEqual(set(s["order"]),set(range(1,28)))
        self.assertTrue(set(lat.CAL["excluded_single_limits"]).isdisjoint(s["frequencies"]))
        for k,v in {"2-11":"1.40(7)","5-10":"8.82(7)","10-11":"14.50(7)","11-12":"3.36(5)",
                    "9-12":"2.52(6)"}.items():
            self.assertEqual(s["frequencies"][k],v)
        self.assertRaises(ValueError,net.complete,{**lat.CAL,"remaining":{}})

    def test_joint_geometry(self):
        for section,r,values in [
            (self.regular,0,("0.28099244","1.69758299","0.20999857","1.58136812")),
            (self.wide,1.5,("0.06097929","1.56115811","0.00897695","1.47755634"))]:
            cases=section["all_readings"],section["without_19"]["all_readings"]
            self.assertEqual([case["count_readings"] for case in cases],[108,99])
            self.assertEqual(tuple(case[t]["lower_nm"] for case in cases for t in ("width","diameter")),values)
            for raw in cases:
                validate_graph(self,raw,r)

    def test_four_reading_bridge(self):
        four=self.regular["without_19"]["after_four"]
        self.assertEqual(four["count_readings"],68)
        self.assertEqual(self.regular["without_19"]["base_planes"],19)
        self.assertEqual(self.wide["without_19"]["base_planes"],23)
        self.assertEqual(four["width"]["minimum_squared_steps"],"882/12295")
        self.assertEqual(self.wide["without_19"]["after_four"]["width"]["minimum_squared_steps"],"2/2967")
        extras=set(lat.CAL["rescue"])
        model=net.reduced(lat.CAL)
        freq=lat.with_extra(model,net.REPAIR)["frequencies"]
        self.assertEqual(len(freq.keys()-extras),64)
        for missing,pts in four["proper_subsets_fixed_5355"].items():
            lhs=[pts[four["order"].index(i)] for i in [9,12,18,6]]
            self.assertEqual(triple(*lhs),0)
            data={k:v for k,v in freq.items() if k!=missing}
            self.assertTrue(independent_fit(four["order"],data,pts,.55,0,(5355,5355)))
            self.assertFalse(independent_fit(four["order"],freq,pts,.55))
        self.assertEqual(set(four["proper_subsets_fixed_5355"]),extras)
        for section,r in [(self.regular,0),(self.wide,1.5)]:
            b=section["without_19"]["after_four"]
            for label in ("width","diameter"):
                self.assertTrue(independent_fit(b["order"],freq,b[label]["witness"],.55,r))

    def test_single_deletion_and_band(self):
        a,b=[s["one_bad_reading"] for s in (self.regular,self.wide)]
        self.assertEqual([a["excluded"],b["excluded"]],[108,107])
        for scan in (a,b):
            self.assertEqual(set(scan["counts"]),set(self.model["frequencies"]))
        self.assertTrue(all(row[-1]==0 for row in a["counts"].values()))
        self.assertEqual([k for k,r in b["counts"].items() if r[-1]],["9-12"])
        plane=b["exceptions"]["9-12"]
        self.assertEqual(b["counts"]["9-12"],[1,328,6,9])
        group=plane["planar_carbon_tuples"]
        self.assertEqual(len(group),8)
        self.assertEqual(len(set(map(str,group))),8)
        for pts in group:
            for subset in combinations(pts,4):
                self.assertEqual(triple(*subset),0)
            p=dict(zip(plane["indices"],pts))
            self.assertEqual([x-y for x,y in zip(p[9],p[12])],[9,9,-13])
        pts=plane["witness"]
        data={k:v for k,v in self.model["frequencies"].items() if k!="9-12"}
        self.assertTrue(independent_fit(plane["order"],data,pts,.55,1.5,(5355,5355)))
        self.assertFalse(independent_fit(plane["order"],self.model["frequencies"],pts,.55,1.5))
        # Square the endpoints independently. No rounded square root is used.
        lo,hi=map(Q,plane["prediction_Hz"])
        self.assertLessEqual(lo**2,Q((5340*306)**2,331**5))
        self.assertGreaterEqual(hi**2,Q((5370*306)**2,331**5))

    def test_repeat(self):
        self.assertEqual(net.remeasure(Q("0.82"),Q(".823"))["status"],"admitted")
        self.assertEqual(net.remeasure(Q(".82437673"))["status"],"admitted")
        self.assertEqual(net.remeasure(Q(".82437674"))["status"],"excluded")
        self.assertEqual(net.remeasure(Q("1.7972"),Q("3.2428"))["status"],"excluded")
        self.assertEqual(net.remeasure(Q(50))["status"],"feasibility unverified")
        for args in [(-1,),(Q(-1),),(Q(1),Q('.98')),(Q(1),float("nan"))]:
            self.assertRaises(ValueError,net.remeasure,*args)

    def test_memoization_does_not_hide_collisions(self):
        # Compare the cached extension with a direct recursion. A core site
        # with no reading to the candidate still excludes its own position.
        doc=self.doc
        cs=lat.constraints(net.DRIFT,self.model)
        search=net._solver(self.model)
        order=[13,22,23]
        for key in ["width","diameter"]:
            section=self.regular["all_readings"]
            pts=section[key]["witness"]
            known={k:tuple(pts[section["order"].index(k)]) for k in lat.CAL["order"]}
            first=lat.extend(known,order,cs)
            self.assertIsNotNone(first)
            self.assertEqual(search(known,order),first)
            self.assertTrue(all(lat._measure(cs,24,j) is None for j in order))
            occupied={**known,24:first[13]}
            nxt=search(occupied,order)
            self.assertEqual(nxt,lat.extend(occupied,order,cs))
            if nxt is not None:
                self.assertNotEqual(nxt[13],first[13])

"""Independent tests of diamond embeddings, uncertainty and retained witnesses."""
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations,product
from math import sqrt
import json
import unittest

from quantum_ruler import lattice as lat
from quantum_ruler.extent import width_square
from quantum_ruler.geometry import DATA


def cubic_sites(limit):
    """Brute alternate FCC generator, no congruence or angle lookup."""
    # If x,y,z are each bounded by L, then 4i=y+z-x-t, t=0 or 1.
    n=limit+1
    for i,j,k in product(range(-n,n+1),repeat=3):
        for t in (0,1):
            p=2*(j+k)+t,2*(i+k)+t,2*(i+j)+t
            if max(map(abs,p))<=limit and p!=(0,0,0):
                yield p


def frequency(p,coefficient):
    r2=sum(x*x for x in p)
    r=sqrt(r2)
    axial=sum(p)/sqrt(3)
    return coefficient*abs(3*(axial/r)**2-1)/r**3


def independent_fit(order,pairs,points,tolerance,rounding=0,coefficients=(5340,5370)):
    mapping=dict(zip(order,points,strict=True))
    if len(set(map(tuple,points)))!=len(order):
        return False
    for xyz in points:
        found=False
        for flag in [0,1]:
            u,v,w=[n-flag for n in xyz]
            if all(m%4==0 for m in (u+v-w,u+w-v,v+w-u)):
                found=True
        if not found:
            return False
    for name,measured in pairs.items():
        a,b=map(int,name.split("-"))
        if a not in mapping or b not in mapping:
            raise AssertionError("missing spins")
        vec=[j-i for i,j in zip(mapping[a],mapping[b])]
        center,digits=measured.split("(")
        f=float(center)
        sigma=int(digits[:-1])*10**(-len(center.split(".")[1]))
        e=2*sigma+.015*f+tolerance+rounding*10**(-len(center.split(".")[1]))
        if frequency(vec,coefficients[0])>f+e+1e-12 or frequency(vec,coefficients[1])<f-e-1e-12:
            return False
    return True


class Lattice(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.proof=json.loads((DATA/"embedding.json").read_text())
        cls.src=lat.CAL
        cls.extra=lat.with_extra(lat.CAL,lat.CAL["auxiliary"]["branches"])

    def test_core_spheres(self):
        cs=lat.constraints(Q('.55'))
        pool=list(cubic_sites(9))
        for key in ('1-4','1-3','2-3','3-6','2-6','6-7'):
            f,s=lat.value_error(self.src["frequencies"][key])
            e=Q(".55")+2*s+Q(".015")*f
            lo,hi=float(f-e),float(f+e)
            self.assertLess(10740/lo,10**3)
            expected={p for p in pool if frequency(p,5340)<=hi and frequency(p,5370)>=lo}
            self.assertEqual(set(lat._vectors(cs[key])),expected)

    def test_external_numbers(self):
        doc=self.proof
        self.assertEqual(doc['active_cluster_indices'],[9,18,12,19,6])
        self.assertEqual(len(self.src["frequencies"]),48)
        self.assertEqual(set(self.src["excluded_single_limits"]),{'2-12','6-19'})
        self.assertEqual(len(self.extra["frequencies"]),72)
        self.assertEqual(len(doc["order"]),12)
        self.assertEqual(doc["counts"][-1],65729)
        self.assertEqual(doc["coplanar_count"],1)
        self.assertEqual(doc["extensions_of_plane_at_13"]["8-12"],0)
        self.assertTrue(all(doc["extensions_of_plane_at_13"][i]>0 for i in ('8','9','12','19')))
        self.assertEqual(doc["threshold"]["outer_base_planes"],10)
        self.assertEqual(doc["after_all"]["diameter"]["minimum_squared_steps"],'248')
        self.assertEqual(doc["after_all"]["width"]["minimum_squared_steps"],'144/35')

    def test_omission_and_threshold(self):
        base=self.proof['coplanar_placement']
        sub=lat.with_extra(self.src,[[13]])
        self.assertTrue(independent_fit(self.src["order"],self.src["frequencies"],base,.55))
        order=self.src["order"]
        pts=[base[order.index(k)] for k in lat.selection()]
        self.assertTrue(lat._planar(pts))
        # Direct primitive-cell enumeration over all possible short vectors from 12.
        # The nonzero lower limit on 12-13 puts the norm below 10 steps.
        p,q=base[order.index(8)],base[order.index(12)]
        for v in cubic_sites(10):
            sign=1 if q[0]%2==0 else -1
            new=[x+sign*t for x,t in zip(q,v)]
            self.assertFalse(independent_fit([8,12,13],{'12-13':'12.20(5)','8-13':'3.36(7)'},[p,q,new],.55))
        threshold=self.proof["threshold"]
        opt=threshold["admitted_placement"]
        self.assertTrue(independent_fit(threshold['order'],sub['frequencies'],opt,.5895567571))
        self.assertFalse(independent_fit(threshold['order'],sub['frequencies'],opt,.5895567570))

    def test_direct_witness(self):
        proof=self.proof['after_all']
        for label in ['width','diameter']:
            pts=proof[label]['witness']
            self.assertTrue(independent_fit(proof['order'],self.extra["frequencies"],pts,.55))
            self.assertTrue(lat.check_placement(pts,Q(".55"),self.extra))
            changed=deepcopy(pts)
            changed[1]=changed[0]
            self.assertRaises(ValueError,lat.check_placement,changed,Q(".55"),self.extra)
            relevant=[pts[proof["order"].index(k)] for k in lat.selection()]
            w=width_square({str(i):[(Q(x),Q(x)) for x in point] for i,point in enumerate(relevant)})[0]
            self.assertGreater(w,0)
            d=max(sum((x-y)**2 for x,y in zip(a,b)) for a,b in combinations(relevant,2))
            selected=w if label=='width' else d
            self.assertEqual(selected,Q(proof[label]['minimum_squared_steps']))
            self.assertGreaterEqual(w,Q("144/35"))
            self.assertGreaterEqual(d,248)

    def test_printing_stress_and_witnesses(self):
        record=self.proof["extra_rounding"]
        self.assertEqual((record["counts"][-1],record["planes"]),(128000,7))
        proof=record["extended"]
        self.assertEqual(proof["count_readings"],72)
        for label,want in [("width",Q(3042,11675)),("diameter",216)]:
            raw=proof[label]
            pts=raw["witness"]
            self.assertTrue(independent_fit(proof["order"],self.extra["frequencies"],pts,.55,1.5))
            group={str(k):pts[proof["order"].index(k)] for k in lat.selection()}
            if label=="diameter":
                score=max(sum((x-y)**2 for x,y in zip(a,b)) for a,b in combinations(group.values(),2))
            else:
                score=width_square({k:[(Q(x),Q(x)) for x in p] for k,p in group.items()})[0]
            self.assertEqual(score,want)
            self.assertEqual(score,Q(raw["minimum_squared_steps"]))
            self.assertTrue(float(raw["lower_nm"])<=.0891*sqrt(score)<float(raw["lower_nm"])+1e-8)

    def test_losing_site_19_allows_a_plane(self):
        omit=self.proof["omission"]
        retained={k:v for k,v in self.extra["frequencies"].items() if 19 not in map(int,k.split("-"))}
        self.assertEqual(len(retained),64)
        self.assertEqual(set(omit["order"]),set(self.extra["order"])-{19})
        self.assertTrue(independent_fit(omit["order"],retained,omit["witness"],.55,0,(5355,5355)))
        for k in [9,18,12,6]:
            x,y,z=omit["witness"][omit["order"].index(k)]
            self.assertEqual(11*x-7*y+z,-20)

    def test_empty_class(self):
        cfg=deepcopy(self.src)
        cfg["frequencies"]["1-4"]="100000(1)"
        self.assertEqual(lat.evaluate(Q(0),cfg)["status"],"inconsistent")
        cfg=deepcopy(self.src)
        cfg["frequencies"].pop("1-4")
        with self.assertRaises(ValueError):
            lat.placements(Q(1,2),cfg)
        self.assertRaises(ValueError,lat.constraints,Q(-1))

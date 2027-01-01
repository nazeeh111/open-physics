"""Check material inference against small systems and independent formulas."""
import json
from fractions import Fraction as Q
from itertools import product
from math import cos, log2, pi
from pathlib import Path
import unittest
import numpy as np

from quantum_ruler.catalog import (B,C,SOURCES,absolute_threshold,bpcb_high,bpcb_row,
                                   copper_row,dimpy_row,distance,pole)
from quantum_ruler.geometry import (DATA,LEFT,RIGHT,NODES,at,cost_floor,dimpy,direct,
                                    down,up,energy_excess,shapes,constants)
from quantum_ruler.matching import entropy_upper, replay, step
from quantum_ruler.plane import plane_direct, cftd, tile_energy
from quantum_ruler.field import reference, plaquette


class Geometry(unittest.TestCase):
    def test_scale(self):
        for t in (Q(-3,7),Q(0),Q(5,13),Q(-1,100000000)):
            self.assertLessEqual(Q(down(t)), t)
            self.assertGreaterEqual(Q(up(t)), t)
        self.assertEqual(up(Q('-0.00004'),4),'0.0000')

    def test_reconstruction(self):
        delta,_ = energy_excess(Q('.07'))
        self.assertEqual(delta,Q(21314510376779,22471622467000000))
        gap,end,short = cost_floor()
        w=(end+short)/2
        self.assertEqual(w,Q("0.1632595"))
        self.assertTrue(1-delta/gap-166*delta/w > 0 > 1-delta/gap-167*delta/w)
        v=dimpy_row(Q('.07'))
        self.assertEqual((v["rectangle_columns"],v["depth_lower"],v["crossing_run_sites"]),
                         (193,386,221))
        self.assertEqual(v["nominal_span_nm"],"144.0768")
        self.assertEqual(v["pair_marginals"]["mean_rung_concurrence_lower"],'0.0149990')
        p=dimpy_row(Q('.07'),Q('.026'),Q('.0045'))
        self.assertEqual(p["rectangle_columns"],24)
        self.assertEqual(p["pair_marginals"]["same_sublattice_pairs"],"unresolved")
        self.assertEqual(dimpy_row(Q('1.5'))["rectangle_columns"],13)
        self.assertEqual(dimpy_row(Q('3'))["test"],'unresolved')

    def test_joint_exchange_bound(self):
        from quantum_ruler import geometry as g
        mid = Q(4,7)
        exact = (Q(18*16,4)-Q(383833456,2**21))/(32*7)
        self.assertEqual(exact,Q(-14552407,29360128))
        self.assertGreater(exact,g.refined_at(mid).bulk)
        self.assertGreater(g.refined_at(mid).bulk,at(mid).bulk)
        self.assertLess(g.refined_costs()[1],cost_floor()[1])
        gap,end,short=g.refined_costs()
        self.assertTrue(gap>=Q('.030558') and end>=Q('.182447') and short>=Q('.142995'))
        for T,a,cap,h,prob in (('.07','6','.000827927',193,'.00046'),
                               ('.1','6','.000922137',172,'.00076'),
                               ('1.5','9/2','.009323997',13,'.00726')):
            delta,pieces=g.refined_excess(Q(T))
            self.assertLessEqual(delta,Q(cap))
            self.assertEqual([p["interval"] for p in pieces],
                             [['20/37','4/7'],['4/7','10/17'],['10/17','21/34']])
            # Paper's shorter decimals must prove the same signs by themselves.
            for width,floor in [(h,prob)]+([(1,'.97290'),(64,'.65236')] if h==193 else []):
                w=Q('.1634675' if h==193 else '.162721')
                loss=Q(cap)/Q('.030558')+(width-1)*Q(cap)/w
                self.assertGreater(1-loss,Q(floor))
            self.assertEqual(dimpy_row(Q(T))['rectangle_columns'],h)
            loss_rates=[Q(n) for p in pieces for n in p["boundary_ratios"]]
            self.assertLessEqual(1-delta/gap-h*max(loss_rates),0)
            if h==193:
                self.assertEqual(len(loss_rates),9)
                self.assertEqual(loss_rates[0],delta/Q('.1634675'))
                self.assertLess(max(loss_rates[1:]),Q('.000815')/Q('.162721'))
                self.assertLess(Q('.000815')/Q('.162721'),loss_rates[0])
                self.assertEqual(g.shapes(delta,*g.refined_costs())['rectangle_columns'],192)
                self.assertEqual(dimpy_row(Q(T))['window_fractions']['64'],'0.65382556')
            for case in pieces:
                self.assertEqual(case['beta'],a)
                lo,hi=map(Q,case["interval"])
                c0,c1,c2=map(Q,case["bernstein_ratios"])
                self.assertEqual(max(c0,c1,c2),Q(case['upper']))
                x,y=map(Q,constants()['trials'][case['trial']])
                p0,p1=map(Q,constants()['pressure'][a])
                # Evaluate the unsplit expression independently, at the smallest
                # physically feasible leg exchange and at the other end.
                for i in range(13):
                    r=lo+(hi-lo)*i/12
                    b=g.refined_at(r).bulk
                    v=p0+(p1-p0)*(r-LEFT)/(RIGHT-LEFT)
                    for j in max(Q('1.36'),Q('.80')/r),min(Q('1.48'),Q('.84')/r):
                        s=Q('.086174')*Q(T)/j
                        actual=(x+y*r+s*v)/(1-Q(a)*s)-b
                        self.assertLessEqual(actual,Q(case['upper']))
                        u=g.refined_at(r)
                        self.assertLessEqual(2*actual/(u.end_cost+u.run_cost),
                                             max(map(Q,case['boundary_ratios'])))
        for lo,hi in ((LEFT,Q('0.58')),(mid,RIGHT),(RIGHT,LEFT)):
            with self.assertRaises(ValueError):
                g._coefficients(Q('.07'),lo,hi,(0,0),Q(6),(0,0))
        self.assertEqual(dimpy_row(Q('.07'),n=18)['bulk_knots'],['20/37','21/34'])
        self.assertEqual(dimpy_row(Q('.07'),Q('.026'))['bulk_knots'],['20/37','21/34'])
        for invalid in (.07,True,Q(-1)):
            with self.assertRaises(ValueError):
                g.refined_excess(invalid)

    def test_sensitivity_and_ring(self):
        for temp in (Q(0),Q('.07'),Q('1.50')):
            nums=[dimpy(temp,Q(i,1000))['rectangle_columns'] for i in range(12)]
            self.assertEqual(nums,sorted(nums,reverse=True))
        finite=dimpy_row(Q('.07'),n=20)
        self.assertLessEqual(finite['rectangle_columns'],20)
        self.assertGreaterEqual(Q(finite['energy_excess_upper']),Q(1,20))
        for n in [1,4,13,17]:
            with self.assertRaises(ValueError):
                dimpy_row(Q('.07'),n=n)
        with self.assertRaises(ValueError):
            dimpy_row(Q('.07'),Q(-1))
        with self.assertRaises(ValueError):
            direct(LEFT,Q('-0.52'))

    def test_strict_boundary(self):
        gap,end,short=cost_floor()
        d=1/(1/gap+2*16/(end+short))
        self.assertEqual(shapes(d,gap,end,short)['rectangle_columns'],16)
        self.assertEqual(shapes(d-Q(1,10**9),gap,end,short)['rectangle_columns'],17)
        self.assertEqual(shapes(gap,gap,end,short)['test'],'unresolved')
        self.assertEqual(shapes(Q(0),gap,end,short,20)['rectangle_columns'],20)
        for r in NODES:
            self.assertEqual(direct(r,at(r).chain)["test"],"unresolved")
            self.assertEqual(direct(r,at(r).chain-Q(1,1000))["test"],"excluded")

    def test_coloring_charge(self):
        # Exhaust the unlabeled partitions at a small size. Use constant
        # multiplicities to expand to valid periodic lengths.
        gap,end,short=cost_floor()
        def extend(prefix):
            if len(prefix)==8:
                yield prefix
            else:
                for x in range(max(prefix)+2):
                    yield from extend(prefix+(x,))
        def runs(a):
            cuts=[i for i in range(len(a)) if a[i-1]!=a[i]]
            return [(j-i)%len(a) for i,j in zip(cuts,cuts[1:]+cuts[:1])]
        for p in extend((0,)):
            a=tuple(t for x in p[:4] for t in [x]*4)
            b=tuple(t for x in p[4:] for t in [x]*4)
            joined=sum(x==y for x,y in zip(a,b))
            charges=runs(a)+runs(b)
            for h in (2,9,12,16):
                d=max(8,h-1)
                good=sum(len(set((a+a)[k:k+h]+(b+b)[k:k+h]))==1 for k in range(16))
                cost=sum(max(int(short*10**6)*d,int(end*10**6)*min(j,d)) for j in charges)
                self.assertGreaterEqual(cost,int((end+short)*10**6)*(joined-good))

    def test_pole(self):
        p=pole()
        self.assertEqual(p['outside_pole_fraction_lower'],'0.0596017')
        self.assertLess(Q(p['pole_moment_ratio_upper']),Q(p['total_moment_ratio_lower']))
        self.assertEqual(absolute_threshold(0),'0.9115610')
        self.assertLess(Q(absolute_threshold(1)),Q(absolute_threshold(32)))


class OtherMaterials(unittest.TestCase):
    def test_reference(self):
        # A small dimerized plaquette spectrum computed without the sign rotation.
        from tests.test_windows import full_spectrum
        from quantum_ruler.windows import Graph
        t,j,r,h=map(Q,('.35','3.5','7','7.8'))
        g=Graph([1,-1,-1,1],[(0,2,2*j),(1,3,2*j),(0,1,r),(2,3,r)],[h]*4)
        ev=full_spectrum(g)
        f=-float(t)*np.log(np.exp(-ev/float(t)).sum())/4
        bound=reference(j,r,h,t,2)
        self.assertTrue(0 <= f-float(bound) < .002)
        s=np.sqrt(3)
        vec=np.array([1.,-s/12])
        m=np.array([[-1.5*float(r),s*float(j)/2],[s*float(j)/2,.5*float(r)-float(j)]])
        self.assertAlmostEqual(float(plaquette(j,r)),vec@m@vec/(vec@vec)/4)

    def test_high_field_change(self):
        h=bpcb_high()
        self.assertLess(Q(h['mean_concurrence_upper']),Q('.000017'))
        low=bpcb_row(Q('.35'),[Q(7)])[0]
        self.assertGreater(Q(low['mean_concurrence_lower']),Q('.214'))
        self.assertTrue(all(0<=Q(q['mean_concurrence_lower'])<=1
                            for q in json.loads(Path('reports/atlas.json').read_text())['bpcb']['settings']))

    def test_plane(self):
        self.assertLessEqual(tile_energy(),Q(constants()['plane']['trial']))
        self.assertEqual(plane_direct(Q('-.58408'))['decision'],'unresolved')
        low = cftd(Q('1.5'),Q('6.17'),Q('.46'))
        self.assertGreater(Q(low['junction_sites_lower']),Q('.0048'))
        self.assertEqual(cftd(Q('8'),Q('6.29'),Q('.46'))['decision'],'unresolved')

    def test_distillation(self):
        row=copper_row(Q('0.40'))
        self.assertEqual(Q(row['entangled_fraction_lower']),Q(1,2))
        self.assertEqual(row["schedule"],((1,2),(2,2)))
        self.assertTrue(Q(".0504")<replay(Q(3,4),row['schedule'])<Q('.0505'))
        self.assertEqual(copper_row(Q('.1'))['status'],"inconsistent")
        self.assertEqual(copper_row(Q('.65'))['status'],"unresolved")
        self.assertEqual(copper_row(Q('.4'),Q('.5'))['status'],"unresolved")
        self.assertAlmostEqual(distance(),5.289)
        for w in [[4,3,2,1],[9,1,1,1],[1,0,0,0]]:
            honest=-sum(x/sum(w)*log2(x/sum(w)) for x in w if x)
            self.assertGreaterEqual(float(entropy_upper(w))+1e-15,honest)
            self.assertAlmostEqual(float(entropy_upper(w)),honest,10)

    def test_integer_round(self):
        w=[9,1,1,1]
        for partner in (1,2,3):
            for size in range(2,6):
                u=step(w,partner,size)
                # Enumerate bit and phase error labels for one recurrence.
                bins=[0,0,0,0]
                for block in product(range(4), repeat=size):
                    if any(x//2!=block[0]//2 for x in block):
                        continue
                    weight=1
                    for x in block:
                        weight*=w[x]
                    bins[2*(block[0]//2)+sum(block)%2]+=weight
                self.assertEqual(u,sorted([2*x for x in bins],reverse=True))

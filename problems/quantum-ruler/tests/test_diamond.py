"""Independent small-state and geometric checks for the diamond reanalysis."""
import copy
from fractions import Fraction as Q
from itertools import combinations,product
from math import sqrt
from unittest import TestCase

import numpy as np

from quantum_ruler.diamond import (OBS,match,positions,value_error,_star_inequality,
                                   assistance,analyze_register,_matching_vertices)
from quantum_ruler.extent import width_square,distance_square


def reduce(v,keep,n):
    rest=[i for i in range(n) if i not in keep]
    x=v.reshape([2]*n).transpose([*keep,*rest]).reshape(1<<len(keep),-1)
    return x@x.conj().T


def concurrence(rho):
    """Wootters' two-spin formula for stress tests only."""
    y=np.array([[0,-1j],[1j,0]])
    yy=np.kron(y,y)
    x=np.linalg.eigvals(rho@yy@rho.conj()@yy)
    vals=np.sqrt(np.maximum(0,x.real))
    return max(0,2*max(vals)-sum(vals))


def ket(n,index):
    v=np.zeros(1<<n,dtype=complex)
    v[index]=1
    return v


def ghz(n):
    return (ket(n,0)+ket(n,-1))/sqrt(2)


def corrected(v,n,keep):
    """Explicit X measurements and conditional phase, then forget the record."""
    others=[i for i in range(n) if i not in keep]
    a=v.reshape([2]*n).transpose([*keep,*others]).reshape(1<<len(keep),-1)
    out=np.zeros((a.shape[0],a.shape[0]),complex)
    for bits in product((0,1),repeat=len(others)):
        w=np.ones(1)
        for t in bits:
            w=np.kron(w,np.array([1,(-1)**t])/sqrt(2))
        post=a@w
        if sum(bits)%2:
            post[len(post)//2:]*=-1
        out+=np.outer(post,post.conj())
    return out


def overlap(rho):
    v=ghz(int(np.log2(len(rho))))
    return np.vdot(v,rho@v).real


class Register(TestCase):
    def test_labels(self):
        d=OBS['imaging']
        ids=match(d)
        self.assertEqual([x['site'] for x in ids.values()],[9,18,12,5,19,6,14,10])
        self.assertEqual(min(Q(x['second_gap_Hz']) for x in ids.values()),1028)
        self.assertEqual(value_error("0.970(11)"),(Q('.97'),Q('.011')))
        duplicate=copy.deepcopy(d)
        duplicate['cluster_kHz'].append(d['cluster_kHz'][8])
        self.assertRaises(ValueError,match,duplicate)
        self.assertRaises(ValueError,value_error,"4.9()")
        b=positions(d)
        for edge,reported in OBS["reported_distance_nm"].items():
            i,j=edge.split("-")
            lo,hi=distance_square(b[i],b[j])
            val,err=value_error(reported)
            self.assertTrue(lo<=val**2<=hi)

    def test_full_register(self):
        r=analyze_register(Q(2),Q(".01"))
        self.assertEqual(len(r['pairs']),45)
        self.assertEqual(r['pair_exclusions'],45)
        self.assertEqual(r['pairs']['e-C7']['lower'],'4/5')
        self.assertEqual(r['pairs']['e-C8']['lower'],'19/25')
        self.assertEqual(r['distinct_output_templates_lower'],9)
        self.assertEqual(r['templates_sufficient'],9)
        self.assertGreater(Q(r['trace_distance_lower']),Q(".07143"))
        self.assertEqual(Q(r['far_minus_near_overlap_lower']),Q('.01'))
        three,_,five,_,seven,eight=r['groups']
        self.assertEqual(Q(three['ghz_floor']),Q('.921'))
        self.assertGreater(Q(three['pair_concurrence_gain_lower']),Q('.30252'))
        self.assertEqual(Q(five['ghz_floor']),Q('.782'))
        self.assertGreater(Q(five['fixed_target_gain_lower']),Q('.04266'))
        self.assertEqual(Q(seven['ghz_floor']),Q('.569'))
        self.assertEqual(Q(seven['genuine_weight_lower']),Q('.138'))
        geom=seven['carbon_geometry_nm']
        self.assertEqual(geom['sites'],["C1","C2","C3","C5","C6"])
        self.assertGreater(Q(geom['slab_width_lower']),Q(".28596"))
        self.assertGreater(Q(geom['diameter_lower']),Q("1.65748"))
        self.assertFalse(eight["common_carbon_factor_certified"])
        self.assertLess(analyze_register(Q(3),Q(".03"))["pair_exclusions"],45)

    def test_helstrom(self):
        v=ghz(2)
        p=np.kron(np.outer(v,v),np.eye(2))
        q=p.reshape([2]*6).transpose(0,2,1,3,5,4).reshape(8,8)
        np.testing.assert_allclose(p@q@p,p/4)
        self.assertAlmostEqual(np.linalg.eigvalsh(p+q)[-1],1.5)
        rng=np.random.default_rng(293)
        for _ in range(20):
            a=rng.normal(size=8)+1j*rng.normal(size=8)
            b=rng.normal(size=8)+1j*rng.normal(size=8)
            x=(p+.1*np.eye(8))@a
            y=(q+.18*np.eye(8))@b
            x/=np.linalg.norm(x)
            y/=np.linalg.norm(y)
            f,g=Q(str(float(np.vdot(x,p@x).real))),Q(str(float(np.vdot(y,q@y).real)))
            dist=sqrt(1-abs(np.vdot(x,y))**2)
            self.assertLessEqual(float(_star_inequality(f,g)),dist+1e-10)
        pairings=_matching_vertices(OBS['register'])
        self.assertEqual(len(pairings),9)
        self.assertEqual(len({frozenset(p) for m in pairings for p in m}),45)

    def test_erasure_sharp(self):
        for n in [3,4,5]:
            first=(1<<(n-2))-1
            second=(1<<n)-1-first
            for floor in ("0.5","0.72","0.921","0.95","1"):
                g=Q(floor)
                bounds=assistance(g)
                v=sqrt(g)*ghz(n)+1j*sqrt((1-g)/2)*(ket(n,first)-ket(n,second))
                raw=reduce(v,[0,1],n)
                out=corrected(v,n,[0,1])
                self.assertAlmostEqual(abs(np.vdot(v,ghz(n)))**2,float(g))
                self.assertAlmostEqual(concurrence(raw),float(bounds['pair_concurrence_missing_upper']),7)
                self.assertAlmostEqual(concurrence(out),float(bounds['pair_concurrence_after_lower']),7)
                self.assertAlmostEqual(overlap(out),float(g))
                self.assertAlmostEqual(.5+abs(raw[0,-1]),float(bounds['erasure_overlap_upper']),7)

    def test_fixed_basis_gain_sharp(self):
        for n in (3,4,5):
            phi=ghz(2)
            minus=phi.copy()
            minus[-1]*=-1
            for g in (Q(0),Q(".48"),Q(".782"),Q(".9"),Q(".98"),Q(1)):
                f=max(g,Q('.9'))
                p=float(g/f)
                u=(sqrt(f)+sqrt(1-f))/sqrt(2)
                v=(sqrt(f)-sqrt(1-f))/sqrt(2)
                plus=ghz(n-2)
                neg=plus.copy()
                neg[-1]*=-1
                state=u*np.kron(phi,plus)+v*np.kron(minus,neg)
                loss=np.kron(phi,neg)
                def change(vec):
                    return overlap(corrected(vec,n,[0,1]))-overlap(reduce(vec,[0,1],n))
                self.assertAlmostEqual(p*abs(np.vdot(state,ghz(n)))**2,float(g))
                self.assertAlmostEqual(p*change(state)+(1-p)*change(loss),
                                       float(assistance(g)["fixed_target_gain_lower"]),8)

    def test_output_all_choices(self):
        rng=np.random.default_rng(633)
        for n in (3,4,5):
            psi=ghz(n)
            x=rng.normal(size=len(psi))+1j*rng.normal(size=len(psi))
            x-=np.vdot(psi,x)*psi
            v=sqrt(.85)*psi+sqrt(.15)*x/np.linalg.norm(x)
            for size in range(2,n):
                for target in combinations(range(n),size):
                    out=corrected(v,n,target)
                    self.assertAlmostEqual(np.trace(out).real,1.)
                    self.assertGreaterEqual(overlap(out),.85-1e-10)
                    before=reduce(v,target,n)
                    self.assertGreaterEqual(overlap(out)-overlap(before),4*.85/3-1-1e-10)

    def test_noise(self):
        self.assertTrue(assistance(Q(".921"))["beats_erasure"])
        self.assertFalse(assistance(Q(".921"),Q(".16"))["beats_erasure"])
        self.assertFalse(assistance(Q(".75"))["beats_fixed_target"])
        self.assertTrue(assistance(Q(".75001"))["beats_fixed_target"])
        for f,d in [(Q(-1),Q(0)),(Q(1),Q(2)),(.7,0)]:
            self.assertRaises(ValueError,assistance,f,d)


class Slabs(TestCase):
    def test_octahedron(self):
        for e in (Q(0),Q(1,10),Q(1,3),Q(1)):
            b={}
            for k in range(6):
                x=[Q(0)]*3
                x[k%3]=Q(1 if k<3 else -1)
                b[str(k)]=[(t-e,t+e) for t in x]
            w,r,n=width_square(b)
            self.assertEqual(w,4*max(Q(0),1-3*e)**2/3)
            self.assertGreater(n,0)

    def test_all_orthants(self):
        b=positions(OBS["imaging"])
        keys=["C1","C2","C3","C6"]
        w,r,n=width_square({k:b[k] for k in keys})
        self.assertGreater(w,Q(".19335")**2)
        for signs in product((-1,1),repeat=3):
            moved={k:[tuple(sorted(x*u+17 for x in pair))
                      for u,pair in zip(signs,b[k])] for k in keys}
            self.assertEqual(width_square(moved)[0],w)

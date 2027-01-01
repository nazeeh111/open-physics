"""Independent state calculations for magnetic entropy constraints."""
from decimal import Decimal,localcontext
from fractions import Fraction as Q
from math import log,sqrt,comb
from pathlib import Path
from unittest import TestCase
import json

import numpy as np

from quantum_ruler import entropy_paths as ep
from quantum_ruler.contracts import analyze_input,verify_input
from tools.entropy_bounds import coefficients,_poly
from tests.test_hot_legs import _partial_transpose as pt,_exp_hermitian as eh
from tests.test_pair_heat import P,KB,hermitian

ROOT=Path(__file__).resolve().parents[1]
HEAT=json.loads((ROOT/"examples/entropy.json").read_text())
WORK=json.loads((ROOT/"examples/entropy-work.json").read_text())
C=log(3)/2
L=log(2)
D=L-C


def S(a):
    return -sum(v*log(v) for v in np.linalg.eigvalsh(a) if v>1e-16)


def reduce_to(a,sites,n,local=2):
    order=list(sites)+[i for i in range(n) if i not in sites]
    x=a.reshape([local]*2*n).transpose(order+[n+j for j in order])
    z=local**len(sites)
    return np.trace(x.reshape(z,len(a)//z,z,len(a)//z),axis1=1,axis2=3)


def jcond(a):
    return S(a)-(S(reduce_to(a,[0],2))+S(reduce_to(a,[1],2)))/2


def component(r,m,t):
    return np.array([[r+m,0,0,0],[0,1-r,t,0],[0,t,1-r,0],[0,0,0,r-m]],float)/2


def unit(v):
    return v/v.trace()


class Entropy(TestCase):
    def test_pair_ceiling(self):
        # NPT via direct partial transpose. Random states have unequal
        # one-site spectra and need not be real or aligned.
        rng=np.random.default_rng(873190)
        checked=0
        for _ in range(400):
            h=rng.normal(size=(4,4))+1j*rng.normal(size=(4,4))
            rho=unit(h@h.conj().T)
            if np.linalg.eigvalsh(pt(rho,1))[0]>=0:
                continue
            self.assertLess(jcond(rho),C)
            checked+=1
        self.assertGreater(checked,200)
        boundary=component(1/3,0,1/3)
        self.assertAlmostEqual(jcond(boundary),C,14)
        self.assertAlmostEqual(np.linalg.eigvalsh(pt(boundary,1))[0],0,14)
        # A one-way conditional entropy bound would be false.
        r,m,d=1/3,.04,.04
        rho=component(r,m,sqrt(r*r-m*m)+1e-5)
        rho[1,1]+=d/2
        rho[2,2]-=d/2
        self.assertLess(np.linalg.eigvalsh(pt(rho,1))[0],0)
        self.assertGreater(S(rho)-S(reduce_to(rho,[0],2)),C)
        self.assertLess(jcond(rho),C)

    def test_bernstein(self):
        for l,h in [(Q(".36"),Q(".44")),(Q(".44"),Q(".8"))]:
            b=coefficients(l,h)
            self.assertGreater(min(map(min,b)),0)
            for s in [Q(1,13),Q(5,16),Q(7,9)]:
                for t in [Q(2,5),Q(1,9),Q(7,8)]:
                    y=sum(c*comb(5,i)*s**i*(1-s)**(5-i)*comb(2,j)*t**j*(1-t)**(2-j)
                          for i,row in enumerate(b) for j,c in enumerate(row))
                    self.assertEqual(y,_poly(l+(h-l)*s,t))

    def test_paths(self):
        rng=np.random.default_rng(417619)
        for n in (3,4,5,6):
            for _ in range(14):
                a=rng.normal(size=(2**n,2))+1j*rng.normal(size=(2**n,2))
                rho=unit(a@a.conj().T)
                pairs=[reduce_to(rho,[j,j+1],n) for j in range(n-1)]
                k=sum(np.linalg.eigvalsh(pt(r,1))[0]<0 for r in pairs)
                self.assertLessEqual(S(rho),L+sum(map(jcond,pairs))+1e-12)
                self.assertLessEqual(S(rho),n*L-D*k+1e-12)
                self.assertLessEqual(S(rho),L+(n-1)*jcond(sum(pairs)/(n-1))+1e-12)
        # Isolated disjoint pairs saturate the entropy cost in the limit.
        q=.5000001*P+.4999999*(np.eye(4)-P)/3
        rho=np.kron(q,np.kron(np.eye(2)/2,q))
        self.assertTrue(0<5*L-S(rho)-2*D<1e-6)

    def test_deficit(self):
        with localcontext() as ctx:
            ctx.prec=62
            for p in (Q(1,4),Q(1,2),Q(1)-Q(1,10**28),Q(1),Q(7,12)):
                a=Decimal(p.numerator)/Decimal(p.denominator)
                u=a*(4*a).ln()
                u+=0 if a==1 else (1-a)*(4*(1-a)/3).ln()
                lo,hi=ep.deficit(p-Q(1,4))
                self.assertLessEqual(lo,Q(u))
                self.assertLessEqual(Q(u),hi)
        for i in range(21):
            x=Q(i,20)
            for j in range(16):
                y=Q(j,20)
                low,high=ep.required_deficit(x,y)
                r=float(max(Q(0),(y-x/4)/(1-x))) if x!=1 else 0
                def w(u):
                    return (.25+u)*P+(.75-u)*(np.eye(4)-P)/3
                if y<Q(1,4):
                    sharp=float(x)*D+(1-float(x))*(2*L-S(w(r)))
                else:
                    sharp=2*L-S(w(float(y)))
                self.assertAlmostEqual(float(low),sharp,12)
                self.assertAlmostEqual(float(high),sharp,12)

    def test_thresholds(self):
        for q,expected in zip(list(ep.targets().values())[:3],[C,L-D/2,L-D/4]):
            self.assertAlmostEqual(float(q["nats_per_spin_upper"]),expected,12)
            self.assertAlmostEqual(float(q["fraction_of_log_two_upper"]),expected/L,11)
        for s,word in [(".54930","open"),(".54931","only rung pairs may be entangled"),
                       (".62122","only rung pairs may be entangled"),(".62123","all pairs separable")]:
            self.assertEqual(ep.limits(Q(s),"symmetric-ladder")["status"],word)
        self.assertEqual(ep.limits(Q(".55"),"ladder")["status"],"open")
        self.assertEqual(ep.limits(Q(".55"),"bravais")["status"],"all pairs separable")
        self.assertEqual(ep.limits(Q(".70"),"no-symmetry")["status"],"inconsistent")
        self.assertEqual(ep.matching(Q(".66"),Q(".5"),Q(".153"))["entangled_then_separable_lower"],"0.1582093277")
        self.assertEqual(ep.matching(Q(".66"),Q(".5"),Q(".18"))["status"],"inconsistent")

    def test_calorimetry(self):
        a=analyze_input(HEAT)
        self.assertEqual(a["status"],"only rung pairs may be entangled")
        q=HEAT["heat"]
        self.assertLessEqual(float(a["entropy_lower_J_per_mol_spin_K"]),4.45+3.6/22+2.5/25-.04)
        with_gap=dict(q,bins=[q["bins"][0]])
        self.assertLess(Q(analyze_input(dict(HEAT,heat=with_gap))["entropy_lower_nats_per_spin"]),
                        Q(a["entropy_lower_nats_per_spin"]))
        for bins in (q["bins"]*2,[q["bins"][1],q["bins"][0]],
                     [dict(q["bins"][0],heat_lower_J_per_mol_spin="-2")]):
            self.assertRaises(ValueError,analyze_input,dict(HEAT,heat=dict(q,bins=bins)))

    def test_work_and_temperature(self):
        r=analyze_input(WORK)
        self.assertEqual(r["matching"]["status"],"loss required")
        self.assertEqual(r["matching"]["entangled_then_separable_lower"],"0.0264956952")
        # The design target is on the scale of an isolated dimer with
        # 0.442 meV exchange. No dimer approximation is used in the proof.
        b=60*2.11*.671714
        def z(t):
            return 1+np.exp(.442/KB/t)+2*np.cosh(b/t)
        def area(t):
            return t/2*log(z(t)/(3+np.exp(.442/KB/t)))*float(ep.R)
        a=area(6.5)-area(7)
        self.assertGreater(a,2.743)
        self.assertLess(a,.5*float(ep.R)*S(unit(eh(.442*P/(7*KB))))/2)
        w=dict(WORK["work"],segments=[
               dict(field_T=[0,5],paired_area_lower_J_per_mol_spin="-.2"),
               dict(field_T=[5,60],paired_area_lower_J_per_mol_spin="2.943")])
        self.assertEqual(analyze_input(dict(WORK,work=w))["matching"],r["matching"])
        self.assertRaises(ValueError,analyze_input,dict(WORK,field_T="3"))
        self.assertRaises(ValueError,analyze_input,dict(WORK,work=dict(w,segments=w["segments"][1:])))

    def test_capacity_boundaries_and_symmetry(self):
        def direct(baseline,label,cold=None,warm=None):
            d=dict(HEAT,symmetry=label,heat=dict(HEAT["heat"],bins=[],
                baseline_lower_J_per_mol_spin_K=baseline,total_debit_J_per_mol_spin_K="0"))
            if cold is not None:
                d["matching"]=dict(cold_magnitude_lower=cold,warm_magnitude_lower=warm)
            return analyze_input(d)
        for a in [direct("5.76314632164397946","bravais"),
                  direct("5.529453812077591","no-symmetry",".50",".153")]:
            self.assertEqual(a["status"],"open")
            self.assertEqual(a["reason"],ep.PRECISION_REASON)
            self.assertNotIn("entangled_then_separable_lower",a.get("matching",{}))
        tight=direct("5.2","symmetric-ladder",".5","0")
        self.assertEqual(tight["status"],"all pairs separable")
        self.assertEqual(tight["matching"]["status"],"loss required")
        self.assertEqual(Q(tight["matching"]["entangled_then_separable_lower"]),Q(".5"))
        self.assertEqual(direct("5.48","bravais",".50",".153")["status"],"inconsistent")

    def test_tamper(self):
        for record in (WORK,HEAT):
            out=analyze_input(record)
            verify_input(record,out)
            self.assertRaises(ValueError,verify_input,record,None)
            self.assertRaises(ValueError,verify_input,record,dict(out,symmetry="bravais"))
            self.assertRaises(ValueError,analyze_input,dict(record,extra=None))
            self.assertRaises(ValueError,analyze_input,dict(record,heat=HEAT["heat"],work=WORK["work"]))

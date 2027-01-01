"""Adversarial point-scan tests and direct trimer variances in spin space."""
from copy import deepcopy
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from pathlib import Path
from math import factorial
import unittest

import numpy as np

from quantum_ruler import scan, scan_archive as copper
from quantum_ruler.contracts import analyze_input,verify_input
from quantum_ruler.directions import cap,inverse,sensor
from quantum_ruler.spectra import read_json

ROOT=Path(__file__).resolve().parents[1]
SAMPLE=read_json(ROOT/"examples"/"scan.json")
REPORT=read_json(ROOT/"reports"/"scan.json")
ARCHIVE=ROOT/".cache"/"copper"


def spin(n):
    pauli=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
    return np.array([[np.kron(np.kron(np.eye(1<<i),p/2),np.eye(1<<(n-i-1)))
                      for p in pauli] for i in range(n)])


class Trimer(unittest.TestCase):
    def test_generic_phases_and_collinear_saturation(self):
        S=spin(3)
        def score(psi,angles):
            m=np.array([np.cos(angles),np.sin(angles)])
            v=np.einsum('ab,bcij,j->aci',m,S,psi)
            mean=np.einsum('aci,i->ac',v,psi.conj())
            return (np.vdot(v,v).real-np.vdot(mean,mean).real)*4/9
        rng=np.random.default_rng(719)
        for i in range(240):
            u=rng.normal(size=8)+1j*rng.normal(size=8)
            psi=u/np.linalg.norm(u)
            self.assertLess(score(psi,rng.uniform(-4,4,3)),2)
        # Work in the computational basis of fixed magnetization +1/2.
        # The best offset makes the maximizing eigenvector self-consistent.
        ids=np.array([1,2,4])
        op=S[0]+S[1]-S[2]
        square=sum(x@x for x in op)
        left,right=0.,.5
        for _ in range(54):
            a=(left+right)/2
            H=square-2*a*op[2]+a*a*np.eye(8)
            values,vectors=np.linalg.eigh(H[np.ix_(ids,ids)])
            v=np.zeros(8,complex)
            v[ids]=vectors[:,-1]
            mag=np.vdot(v,op[2]@v).real
            if mag>a:left=a
            else:right=a
        f=13/4-a+a*a+np.sqrt(9/4-2*a+4*a*a)
        self.assertAlmostEqual(a,mag,12)
        self.assertAlmostEqual(f,values[-1],12)
        self.assertAlmostEqual(score(v,[0,0,np.pi]),4*f/9,12)
        self.assertLess(f,4.5)
        self.assertGreater(f,4.25)

    def test_two_and_three_global_vs_regional(self):
        self.assertEqual(cap(3,3),cap(2,3))
        self.assertEqual(cap(3,3,regional=True),Q(19,9))
        self.assertEqual(inverse(Q(2),sensor("trace")),2)
        self.assertEqual(inverse(Q("2.00000000001"),sensor("trace")),4)
        self.assertEqual(inverse(Q("2.00000000001"),sensor("one")),3)
        self.assertEqual(inverse(Q("2.00000000001"),sensor("trace"),True),3)

    def test_projector_model_full_transition_sums(self):
        for n in (2,4):
            S=spin(n)
            side=n//2
            dim=1<<n
            sides=S[:side].sum(0),S[side:].sum(0)
            left,right=sides
            # Select simultaneous maximal side spins and zero total spin.
            def sq(v):return sum(j@j for j in v)
            h=2*sq(left+right)-sq(left)-sq(right)
            e,U=np.linalg.eigh(h)
            self.assertLess(e[0],e[1]-.1)
            for op in left-right:
                A=U.conj().T@op@U
                self.assertAlmostEqual(abs(A[0,0]),0)
                self.assertAlmostEqual(sum(abs(A[0,1:])**2)/n,(n+4)/12)
                self.assertAlmostEqual(np.sum(abs(A[1:,1:])**2)/n,dim/4-2*(n+4)/12)


class Resolution(unittest.TestCase):
    def test_outward_rounding(self):
        def atan(m):
            q=Q(1,m)
            partial=sum((-1)**j*q**(2*j+1)/(2*j+1) for j in range(20))
            return partial,partial+q**41/41
        a,b=atan(5)
        c,d=atan(239)
        self.assertLess(2*(16*b-4*c)*scan.C0**2,1)
        self.assertGreater(2*(16*a-4*d)*scan.C1**2,1)
        self.assertGreater(sum(Q(64)**k/factorial(k) for k in range(90)),2**90)
        with localcontext() as ctx:
            ctx.prec=55
            for n in (0,1,11,100,4789,6399,6400,7777,100000):
                z=Q(n,100)
                ref=(-D(n)/100).exp()
                lo=scan.decay(z,False)
                hi=scan.decay(z)
                self.assertLessEqual(lo,ref)
                self.assertGreaterEqual(hi,ref)
                self.assertLess(hi-lo,Q(1,10**10))

    def test_slope_and_independent_coordinate_shifts(self):
        self.assertEqual(analyze_input(SAMPLE),REPORT)
        verify_input(SAMPLE,REPORT)
        self.assertEqual(REPORT['possible_exceptions'],[3])
        self.assertEqual({tuple(t['rows']) for t in REPORT['contradictions']},{(1,3,5),(2,3,4)})
        self.assertEqual(REPORT['depth_lower'],4)
        self.assertEqual(REPORT['fisher_lower'],'2.0229664587')
        self.assertGreater(Q(REPORT['fisher_per_gain_lower']),Q("2.24774"))
        self.assertLess(Q(REPORT['certificate']['peak_upper']),Q("1.00007"))
        self.assertEqual(scan.report(dict(SAMPLE,bad_rows=0))['status'],'incompatible')
        self.assertEqual(scan.report(dict(SAMPLE,gain_lower='.8894'))['depth_lower'],2)
        self.assertEqual(scan.report(dict(SAMPLE,gain_lower='.8898'))['depth_lower'],4)
        self.assertEqual(scan.report(dict(SAMPLE,response=scan.AXIS))['depth_lower'],3)
        alt=dict(SAMPLE,sample_error_meV='.0015',guard=[7,'.0004'])
        self.assertEqual(scan.report(alt)['depth_lower'],2)
        self.assertEqual(scan.report(dict(alt,gain_lower='.928'))['depth_lower'],4)
        self.assertEqual(scan.report(dict(alt,gain_lower='.927'))['depth_lower'],2)

    def test_elastic_guard_can_lie_below_the_response_center(self):
        # An elastic unit mass is achievable as a low-temperature limit
        # on ten spins with a thermally occupied symmetric spin-5 sector.
        # A center at .20 is seen at coordinates 0 and .24. The worst
        # guard is at the LEFT endpoint, far from that center.
        d=dict(SAMPLE,source="Elastic control",kind="simulation",gain_lower=1,
               bad_rows=0,triples=[],separators=[],temperature_max_K='.005',
               sigma_meV=['.05','.05'],sample_error_meV='.10',
               center_error_meV='.20',cuts_meV=['.01','.02','.03'],
               guard=[1,'.9'],weights=[[2,1]],
               samples=[[1,'.10','.002','.003'],[2,'.34','5.79','5.80']])
        for u,(_,x,l,h) in zip((Q(0),Q('.24')),d['samples']):
            self.assertLessEqual(abs(u-Q(x)),Q('.10'))
            self.assertLess(Q(l),scan.gaussian(u-Q('.20'),Q('.05'),False))
            self.assertGreater(Q(h),scan.gaussian(u-Q('.20'),Q('.05')))
        with self.assertRaisesRegex(ValueError,"guard weight"):
            scan.report(d)
        safe=scan.report(dict(d,guard=[1,10000]))
        self.assertEqual(safe['fisher_lower'],'0.0000000000')
        self.assertEqual(safe['status'],'open')

    def test_guard_interval_both_endpoints(self):
        for pos in ('.05','.10','.12','.16','.17','.20','.28'):
            sigma0=Q('.03')
            sigma1=Q('.05')
            p=Q(pos)
            points=((Q('.35'),Q(1)),)
            radius=Q('.01')
            out=scan.envelope(points,(p,Q(20)),sigma0,sigma1,Q('.01'),
                              (Q('.15'),Q('.21'),Q('.28')),Q('.30'),radius)
            guard=Q(out[1]['guard_required_upper'])
            for actual in (p-radius,p,p+radius):
                for width in (sigma0,sigma1):
                    for z in map(Q,('-.16','.06','.16')):
                        # The bounded code must dominate both possible
                        # true guards for each allowed center.
                        d=((Q('.34')-z)**2-(actual-z)**2)/(2*width**2)
                        self.assertLessEqual(scan.decay(d,False),guard)

    def test_boundary_certificate_and_fail_closed(self):
        data=dict(SAMPLE,sigma_meV=['.03686','.05'])
        result=scan.report(data)
        self.assertEqual(result['status'],'incompatible')
        self.assertNotIn("depth_lower",result)
        self.assertEqual(result["contradictions"][-1]['rows'],[8,11,12,15,16])
        self.assertLess(Q(result["contradictions"][-1]["interior_ceiling"]),Q('-.00010'))
        self.assertGreater(Q(result["contradictions"][-1]["margin_lower"]),Q('.00211'))
        broken=deepcopy(data)
        broken['separators'][0]['coefficients'][1][1]='8'
        with self.assertRaises(ValueError):scan.report(broken)
        weaker=scan.report(dict(SAMPLE,triples=[],separators=[]))
        self.assertEqual(weaker['status'],'open')
        self.assertNotIn('fisher_lower',weaker)
        with self.assertRaises(ValueError):scan.report(dict(SAMPLE,guard=[7,'.00001']))

    def test_schema_and_tampering(self):
        for delta in (dict(kind="result"),dict(bad_rows=True),dict(response="equal"),
                      dict(gain_lower=-1),dict(samples=SAMPLE["samples"]*2),
                      dict(sigma_meV=[".04",".01"]),dict(center_error_meV="-1"),
                      dict(triples=[[1,3,999,0]]),dict(weights=[[2,1],[2,2]]),
                      dict(guard=[9,".0004"]),dict(blind=True)):
            with self.assertRaises(ValueError):scan.report(dict(SAMPLE,**delta))
        for broken in (dict(REPORT,depth_lower=5),dict(REPORT,possible_exceptions=[]),
                       dict(REPORT,exact_slope='3'),dict(REPORT,four_spin_factor_forced=1)):
            with self.assertRaises(ValueError):verify_input(SAMPLE,broken)
        with self.assertRaises(ValueError):verify_input(dict(SAMPLE,gain_lower='0.95'),REPORT)

    def test_reported_completions(self):
        v=read_json(ROOT/"reports"/"copper-scan.json")
        self.assertEqual(v["certificate"],REPORT)
        self.assertEqual((v["rows"],v["negative_central"]),(68,24))
        self.assertEqual(len(v["completions"]),8)
        for c in v["completions"]:
            self.assertEqual(c["other_rows"],67)
            self.assertGreater(Q(c["exception_residual_lower"]),Q(c["error_multiple"]))
            self.assertLess(Q(c["occupied_upper"]),1)
            self.assertLess(Q(c["worst_retained_in_listed_errors_upper"]),Q(c["error_multiple"]))

    @unittest.skipUnless((ARCHIVE/copper.FILE).is_file(),"use tools.fetch_archive for independent replay")
    def test_rebuild_with_pinned_measurements(self):
        self.assertEqual(copper.example(ARCHIVE),SAMPLE)
        self.assertEqual(copper.reproduce(ARCHIVE),read_json(ROOT/"reports"/"copper-scan.json"))
        with self.assertRaises(ValueError):
            copper.completion(copper.read(ARCHIVE),2,Q(1),"constant")
        self.assertEqual(len(copper.study(ARCHIVE)["profiles"]),10)

if __name__=="__main__":
    unittest.main()

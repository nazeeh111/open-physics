"""Local exact cut/feasibility checks and thermal dimer-array controls."""
from fractions import Fraction as Q
from decimal import Decimal, localcontext
from pathlib import Path
from unittest import TestCase
import json
import numpy as np

from quantum_ruler import bridges as b, quartet as q
from tools import bridge_bounds as checks

I=np.eye(2)
pauli=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]


def dot(n,i,j):
    out=np.zeros((1<<n,1<<n),complex)
    for p in pauli:
        unit=np.ones(1)
        for k in range(n):
            unit=np.kron(unit,p/2 if k in (i,j) else I)
        out+=unit
    return out.real


def quartet():
    a=dot(4,0,1)
    c=dot(4,2,3)
    return (a+c)/2+.75*np.eye(16),-dot(4,1,2)


def at(v,matrices):
    return np.array([np.vdot(v,m@v).real for m in matrices])


class TwoMoments(TestCase):
    def test_envelope(self):
        # Support in all directions of the plane. The curved part is
        # already realized in the total-spin-zero sector.
        T,A=quartet()
        for t in np.linspace(0,2*np.pi,145):
            x,y=np.cos(t),np.sin(t)
            hi=np.linalg.eigvalsh(x*T+y*A)[-1]
            singlet=np.linalg.eigvalsh([[0,y*np.sqrt(3)/4],[y*np.sqrt(3)/4,x+y/2]])[-1]
            self.assertAlmostEqual(max(singlet,x-y/4),hi)
        for (p,a),ok in [((0,0),True),((0,1),False),((1,2),True),
                         ((3,3),True),((4,3),False),((4,-1),True)]:
            self.assertEqual(q.physical(Q(p,4),Q(a,4)),ok)

    def test_single_cut_and_critical_region(self):
        lo,hi=q.critical()
        self.assertLess(lo,hi)
        self.assertLess(hi-lo,Q(1,10**20))
        t=float(hi)
        T,A=quartet()
        vals,vec=np.linalg.eigh((2*t*T-A)[:8,:8])
        self.assertAlmostEqual(vals[0],0)
        qb,ab=at(np.r_[vec[:,0],np.zeros(8)],(T,A))
        self.assertAlmostEqual(ab,2*t*qb)
        vals,vec=np.linalg.eigh(2*t*T-A)
        qc,ac=at(vec[:,0],(T,A))
        self.assertGreater(min(qc,qb),1/6)
        # Three states attaining the critical-cut solution.
        for ratio in (1.3,1.8,2.33):
            d=.16
            w=np.linalg.solve([[qb,qc],[ab,ac]],[d,ratio*d])
            self.assertTrue(min(w)>0 and sum(w)<1)
            witness=q.minimum(Q(".16"),Q(str(ratio))*Q(".16"))
            self.assertEqual(witness["branch"],"critical cut")
            self.assertAlmostEqual(w[1],float(witness["weight_lower"]),9)
            self.assertLessEqual(w[1],float(witness["minimum_upper"]))
        self.assertFalse(q.minimum(Q(".12"),Q(".12"))["excluded"])
        self.assertFalse(q.minimum(Q(".1"),lo/5)["excluded"])
        self.assertTrue(q.minimum(Q(".1"),hi/5)["excluded"])

    def test_singlet_mixture(self):
        # Reproduce the example with explicit complex vectors.
        singlet=np.array([0,1,-1,0])/np.sqrt(2)
        T,A=quartet()
        state=(np.eye(16)+A/4)@np.kron(singlet,singlet)
        state/=np.linalg.norm(state)
        trip,align=at(state,(T,A))
        self.assertAlmostEqual(trip,3/259)
        self.assertAlmostEqual(align,51/518)
        # Translation doubles the chain period and dilutes the weak dot.
        result=q.minimum(Q(3,259),Q(51,1036))
        self.assertEqual(result["branch"],"singlet mixture")
        self.assertEqual(result["weight_lower"],"0.2287644787")
        pure=q.minimum(Q(3,259),Q(51,518))
        self.assertEqual(pure["weight_lower"],"1.0000000000")
        self.assertEqual(pure["minimum_upper"],"1.0000000000")

    def test_exact_interval_and_gain(self):
        d=json.loads(Path("examples/bridge.json").read_text())
        r=q.bridge_report(d)
        self.assertEqual(r["cross_pairs"],"separable")
        self.assertEqual(r["certificate"]["weight_lower"],"0.1650256410")
        self.assertTrue(r["certificate"]["optimal"])
        for key in ("weak_sum","weak_difference","strong_sum_mean"):
            d[key]=[str(Q(x,723)) for x in d[key]]
        self.assertEqual(q.bridge_report(d)["certificate"],r["certificate"])
        with self.assertRaises(ValueError):
            q.bridge_report(d,r)
        d["symmetry"]="none"
        self.assertEqual(q.bridge_report(d)["cross_pairs"],"open")
        d.update(weak_sum=[3,3],weak_difference=[3,3],strong_sum_mean=[0,0])
        self.assertEqual(q.bridge_report(d)["status"],"unresolved")
        d["weak_difference"]=[4,4]
        with self.assertRaises(ValueError):
            q.bridge_report(d)

    def test_physical_polygon(self):
        # Points and degenerate lines, not just rectangles of nonzero area.
        for i in range(10):
            for j in range(10):
                p,a=Q(i,9),Q(j,9)
                x,y,z=p,Q(3,2)-p,a
                self.assertEqual(q.compatible((x,x),(y,y),(z,z)) is not None,
                                 q.physical(z,Q(3,4)-p))
        # The only feasible point on p=0 is q=3/4.
        self.assertEqual(q.compatible((Q(0),Q(0)),(Q(3),Q(3)),(Q(0),Q(2))),
                         (Q(3,4),Q(3,4)))
        for i in range(15):
            plus=(Q(i,12),Q(i+2,12))
            minus=(Q(2,3),Q(5,3))
            strong=(Q(1,16),Q(1,10))
            result=q.compatible(plus,minus,strong)
            if result:
                z,a=result
                self.assertTrue(q.physical(z,a))
                u=Q(3,4)-a,Q(3,4)+a,z
                lo=max(x[0]/t for x,t in zip((plus,minus,strong),u))
                hi=min(x[1]/t for x,t in zip((plus,minus,strong),u))
                self.assertLessEqual(lo,hi)

    def test_translation_can_invalidate_a_locally_physical_band(self):
        data=json.loads(Path("examples/bridge.json").read_text())
        data.update(weak_sum=[9,9],weak_difference=[21,21],strong_sum_mean=[2,2])
        local=q.bridge_report(data)
        self.assertEqual(local["status"],"excluded")
        self.assertEqual(local["cross_pairs"],"open")
        self.assertTrue(local["certificate"]["optimal"])
        data["symmetry"]="isotropic-translated-dimers"
        with self.assertRaisesRegex(ValueError,"translated"):
            q.bridge_report(data)
        # Merely intersecting the three marginal bands separately would
        # miss such conflicts. The same common gain must work throughout.
        data["weak_difference"]=[17,21]
        r=q.bridge_report(data)
        p=r["feasible_local_moments"]
        self.assertLessEqual(Q(p["a"]),Q(1,10)+3*Q(p["q"])/2)
        self.assertFalse(r["certificate"]["optimal"])
        self.assertIsNone(r["certificate"]["minimum_upper"])
        self.assertIn("unverified",r["compatibility"])


class DimerArrays(TestCase):
    def test_strict_star_and_cuts(self):
        checks.local()
        spec=next(b.stars(b.TABLE["scenarios"]["dispersion"]))
        rows=checks.star(spec,(1,1,1,1))
        vector=checks.propose(rows)
        self.assertTrue(checks.dominates(rows,vector))
        vector[0]=0
        self.assertFalse(checks.dominates(rows,vector))
        self.assertFalse(checks.semidefinite([[0,1],[1,1]]))
        self.assertTrue(checks.semidefinite([[0,0],[0,1]]))

    def test_integer_trial(self):
        # Eight dimers, all 65536 amplitudes. A spin dot multiplies by
        # -1/4 plus half the permutation exchanging two spin labels.
        v=np.ones(1,dtype=int)
        for _ in range(8):
            v=np.kron(v,[0,1,-1,0])
        def exchange(a,i):
            return 2*a.reshape([2]*16).swapaxes(i,i+1).ravel()-a
        def coupling(a):
            return sum(exchange(a,i) for i in range(1,15,2))
        x=coupling(v)
        self.assertEqual(v@x,0)
        self.assertEqual(Q(int(x@x),16*int(v@v)),Q(21,16))
        self.assertEqual(Q(int(x@coupling(x)),64*int(v@v)),-Q(21,32))
        number=sum(exchange(x,i)+3*x for i in range(0,16,2))
        np.testing.assert_array_equal(number,8*x)
        for s in b.TABLE["scenarios"].values():
            a=Q(s["trial"])
            m=4*a.denominator*v-a.numerator*x
            j=Q(s["strong_meV"][1])
            k=Q(s["along_meV"][0])
            cost=sum(int(m@exchange(m,i))+3*int(m@m) for i in range(0,16,2))
            gain=-Q(j*cost+k*int(m@coupling(m)),64*int(m@m))
            self.assertEqual(gain,b.trial(s))

    def test_exponential_enclosures(self):
        with localcontext() as ctx:
            ctx.prec=60
            for i in range(81):
                x=Q(i,20)
                z=Decimal(i)/20
                a=b.exp_ceiling(x)
                self.assertGreaterEqual(Decimal(a.numerator)/a.denominator,z.exp())
                a=b._negative_exp(x*12)
                self.assertGreaterEqual(Decimal(a.numerator)/a.denominator,(-z*12).exp())

    def test_cold_and_hot(self):
        for profile in b.TABLE["scenarios"]:
            cold=b.model(Q(".3"),profile)
            self.assertEqual(cold["low_temperature"]["cross_pairs_if_symmetric"],"separable")
            self.assertGreater(Q(cold["low_temperature"]["four_spin_weight_lower"]),Q(".036"))
            self.assertEqual(b.model(Q("7"),profile)["high_temperature"]["all_pairs"],"separable")
            self.assertEqual(b.model(Q(".3"),profile,Q(".003"))["verdict"],"open")
            self.assertEqual(b.model(Q("7"),profile,Q(".0001"))["verdict"],"open")
        self.assertEqual(b.model(Q(".40"))["low_temperature"]["cross_pairs_if_symmetric"],"open")
        self.assertEqual(b.model(Q(".50"))["verdict"],"open")
        self.assertGreater(Q(b.model(Q(".30"))["low_temperature"][
             "allowed_extra_width_strictly_below_meV_per_spin"]),Q(".000392"))
        self.assertEqual(b.model(Q(".30"),width=Q(".000393"))["verdict"],"open")
        for time in [Q(-1),True,.3]:
            with self.assertRaises(ValueError):
                b.model(time)

    def test_heat_envelope_at_intermediate_link(self):
        for profile in b.TABLE["scenarios"].values():
            for T in (6,7,10):
                cap=b.hot(Q(T),profile)["two_dimer_cost_upper"]
                _,j,_,k,r,_=map(float,b._weights(profile))
                beta=1/(float(b.KB_LO)*T)
                f=lambda t:np.expm1(t)/t
                for w in np.linspace(0,k,41):
                    x=.75*beta*w*f(beta*j)
                    y=.75*beta*(4*(k+r)-2*w)*f(beta*j/2)
                    self.assertLessEqual(np.exp(x)*(np.exp(y)-y)-1,float(cap))

    def test_audit_separate_from_thermal_model(self):
        report=b.study()
        self.assertEqual(report["two_bond_fit"]["status"],"unresolved")
        for profile in b.TABLE["scenarios"]:
            item=b.work_audit(profile)
            self.assertIs(item["entanglement_inferred_from_integral"],False)
            for key in ("ground_interpretation","isothermal_interpretation"):
                self.assertEqual(item[key]["status"],"open" if profile=="aggregate" else "incompatible")
        self.assertEqual(b.work_audit()["relative_work"]["status"],"open")
        narrow=b.work_audit("narrow")
        self.assertEqual(narrow["aligned_exchange"]["status"],"incompatible")
        self.assertEqual(Q(narrow["aligned_exchange"]["model_range"][1]),Q(".071125"))
        self.assertEqual(Q(narrow["relative_work"]["upper_meV_per_spin"]),Q("-.2415"))
        self.assertEqual(narrow["relative_work"]["clearance_meV_per_spin"],"0.0023777519")
        self.assertEqual(b.work_audit("narrow",Q(".002378"))["relative_work"]["status"],"open")
        self.assertEqual(b.work_audit(extra=Q(".001"))["isothermal_interpretation"]["status"],"open")

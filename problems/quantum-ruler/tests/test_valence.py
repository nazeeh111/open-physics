"""Full four-spin Hilbert space, without assuming the total-spin subspace."""
from fractions import Fraction as Q
from itertools import combinations
from math import sqrt
from pathlib import Path
import json
import unittest
import numpy as np

from quantum_ruler import valence as v
from quantum_ruler.contracts import analyze_input,verify_input

ROOT=Path(__file__).resolve().parents[1]
SINGLET=np.array([0,1,-1,0])/sqrt(2)
X=np.kron(SINGLET,SINGLET)
Y=-X.reshape((2,)*4).transpose(0,2,3,1).ravel()
D=X-Y
S=(X+Y)/sqrt(3)


def projector(z):
    return np.outer(z,z.conj())


def swap(z,i,j):
    return np.swapaxes(z.reshape((2,)*4),i,j).ravel()


def singlet_edge(i,j):
    return (np.eye(16)-np.column_stack([swap(z,i,j) for z in np.eye(16)]))/2


def partial(rho,i,j):
    order=[i,j,*sorted(set(range(4))-{i,j})]
    return np.trace(rho.reshape((2,)*8).transpose(order+[x+4 for x in order]).reshape(4,4,4,4),axis1=1,axis2=3)


def concurrence(rho):
    y=np.array([[0,-1j],[1j,0]])
    f=np.kron(y,y)
    roots=np.sqrt(np.maximum(0,np.linalg.eigvals(rho@f@rho.conj()@f).real))
    return max(0,2*max(roots)-sum(roots))


def twirl(rho):
    # A shared random Pauli removes all off-diagonal Bell elements.
    # Average over cyclic Pauli-axis permutations to mix triplets.
    x=np.array([[0,1],[1,0]])
    y=np.array([[0,-1j],[1j,0]])
    z=np.diag([1,-1])
    r=(np.eye(2)-1j*(x+y+z))/2
    out=np.zeros((4,4),complex)
    for a in [np.eye(2),r,r@r]:
        for b in [np.eye(2),x,y,z]:
            p=np.kron(a@b,a@b)
            out+=p@rho@p.conj().T/12
    return out


EDGES=[(0,1),(2,3),(1,2),(0,3)]
H=sum(singlet_edge(i,j) for i,j in EDGES)
P=projector(X)+projector(Y)
P0=projector(S)+projector(D)


def trace_distance(p,q):
    return abs(np.linalg.eigvalsh(p-q)).sum()/2


def pure_pair(p,q,tail):
    # Positive overlap signs minimize singlet-sector population.
    a=(sqrt(p)+sqrt(q))/sqrt(3)
    b=sqrt(p)-sqrt(q)
    return a*S+b*D+sqrt(max(0,1-a*a-b*b))*tail


class Valence(unittest.TestCase):
    def test_spin_sectors(self):
        self.assertAlmostEqual(X@Y,.5)
        self.assertAlmostEqual(S@S,1.)
        self.assertAlmostEqual(D@D,1.)
        np.testing.assert_allclose(P,1.5*projector(S)+.5*projector(D),atol=1e-14)
        np.testing.assert_allclose(D,swap(X,1,2),atol=1e-14)
        for k,z in enumerate((X,Y)):
            projectors=[singlet_edge(*a) for a in EDGES[2*k:2*k+2]]
            np.testing.assert_allclose(projectors[0]@projectors[1],projector(z),atol=1e-14)
        residual=H-2*P
        np.testing.assert_allclose(residual@P0,0,atol=1e-13)
        eigen=np.linalg.eigvalsh(residual)
        np.testing.assert_allclose(eigen,[0]*7+[1]*6+[2]*3,atol=1e-13)
        self.assertTrue(np.all(np.linalg.eigvalsh(2*(np.eye(16)-P0)-residual)>-1e-13))

    def test_attainment_and_rotation(self):
        eig,vec=np.linalg.eigh(H-2*P)
        self.assertAlmostEqual(eig[-1],2)
        for p,q in [(.78,.66),(.72,.66),(.13,.21),(.57,.19),(.8,.12),(.75,.75)]:
            pp,qq=Q(str(p)),Q(str(q))
            out=v.export_pair((pp,pp),(qq,qq),aligned=True)
            self.assertEqual(out["status"],"bounded")
            for j,last in enumerate((np.eye(16)[0],vec[:,-1])):
                z=pure_pair(p,q,last)
                self.assertAlmostEqual(abs(X@z)**2,p,12)
                self.assertAlmostEqual(abs(Y@z)**2,q,12)
                rho=projector(z)
                state=twirl(sum(partial(rho,*edge) for edge in EDGES)/4)
                self.assertAlmostEqual(concurrence(state),float(out["concurrence"][j]),7)
                self.assertAlmostEqual(z@P0@z,float(out["aligned"]["total_spin_zero"][0]),9)
            z=pure_pair(p,q,np.eye(16)[0])
            rho=P0@projector(z)@P0+(1-z@P0@z)*projector(np.eye(16)[0])
            r=np.column_stack([t.reshape((2,)*4).transpose(3,0,1,2).ravel() for t in np.eye(16)])
            self.assertAlmostEqual(trace_distance(rho,r@rho@r.T),float(out["aligned"]["quarter_turn_distance_lower"]),9)

    def test_incompatible_exact_and_possible_ensembles(self):
        # A fully separable state and a pure genuinely entangled state
        # both give the two printed exchange-pulse means exactly.
        prob=np.zeros(16)
        prob[5]=.52
        prob[3]=.32
        prob[0]=.16
        rho=np.diag(prob)
        z=pure_pair(.13,.21,(np.eye(16)[0]+np.eye(16)[-1])/sqrt(2))
        self.assertAlmostEqual(z@z,1)
        for t in (rho,projector(z)):
            self.assertAlmostEqual(X@t@X,.13)
            self.assertAlmostEqual(Y@t@Y,.21)
        for mask in range(1,8):
            ids=sorted(range(4),key=lambda i:-((mask>>i)&1))
            q=z.reshape((2,)*4).transpose(ids).reshape(2**mask.bit_count(),-1)
            self.assertGreater(np.linalg.svd(q,compute_uv=False)[1],1e-3)
        self.assertIsNone(v._aligned(Q(1),Q(1),Q(".24"),Q(".24")))
        self.assertIsNotNone(v._aligned(Q(1),Q(1),Q(".24"),Q(".25")))
        self.assertEqual(v.compare([(Q(1),Q(1))]*2,[(Q(0),Q(0))]*2,aligned=True)["status"],"inconsistent")
        self.assertEqual(v.compare([(Q(1),Q(1))]*2,[(Q(0),Q(0))]*2,aligned=False)["status"],"decrease")

    def test_random_four_spin_states(self):
        rng=np.random.default_rng(8172)
        for _ in range(140):
            vec=rng.normal(size=16)+1j*rng.normal(size=16)
            vec=vec+rng.normal()*7*S+rng.normal()*5*D
            vec/=np.linalg.norm(vec)
            rho=projector(vec)
            p,q=[abs(u@vec)**2 for u in (X,Y)]
            intervals=[]
            for m in (p,q):
                l,h=[min(1,max(0,m+i*rng.random()*.17)) for i in (-1,1)]
                intervals.append((Q(str(l)),Q(str(h))))
            b=v.export_pair(*intervals,aligned=True)
            self.assertEqual(b["status"],"bounded")
            f=(H@rho).trace().real/4
            werner=f*projector(SINGLET)+(1-f)*(np.eye(4)-projector(SINGLET))/3
            np.testing.assert_allclose(twirl(sum(partial(rho,*edge) for edge in EDGES)/4),werner,atol=1e-13)
            for key,value in (("total_spin_zero",np.trace(P0@rho).real),("diagonal_singlets",abs(D@vec)**2),
                              ("symmetric_rvb",abs(S@vec)**2),("concurrence",max(0,2*f-1))):
                lo,hi=map(float,(b if key=="concurrence" else b["aligned"])[key])
                self.assertLessEqual(lo-1e-10,value)
                self.assertGreaterEqual(hi+1e-10,value)

    def test_different_inputs(self):
        for p,q in [(Q(".78"),Q(".66")),(Q(".72"),Q(".66")),(Q(1),Q(1)),(Q(0),Q(0))]:
            row=v.drift_frontier(p,q)
            a,b=map(lambda k:float(Q(k)),row["horizontal_weights_at_threshold"])
            s,t=(z*projector(X)+(1-z)*projector(Y) for z in (a,b))
            self.assertGreaterEqual(X@s@X+1e-13,float(p))
            self.assertGreaterEqual(Y@t@Y+1e-13,float(q))
            self.assertAlmostEqual(trace_distance(s,t)**2,float(Q(row["minimum_squared"])),13)
        r=v.drift_frontier(Q(".78"),Q(".66"),Q(".21939"))
        self.assertEqual(r["status"],"both split excluded")
        self.assertEqual(v.drift_frontier(Q(".78"),Q(".66"),Q(".2194"))["status"],"both split possible")

    def test_distinct_ensemble_guarantees(self):
        p,q,delta=map(Q,(".76",".64",".10"))
        r=v.drift_frontier(p,q,delta)
        self.assertEqual(r["genuine_weight_lower_each"],"0.2000000000")
        self.assertEqual(r["genuine_weight_lower_on_equal_mixture"],"0.2535898384")
        self.assertTrue(r["proven_sharp_for_both_weight_bounds"])
        def mix(s,x,y):
            self.assertAlmostEqual(s+x+y,1)
            self.assertGreaterEqual(min(s,x,y),-1e-14)
            return s*projector(S)+x*projector(X)+y*projector(Y)
        for idx,coeff in enumerate([((15,41,19),(30,26,19)),((30,31,14),(15,31,29))]):
            a,b=(mix(*(val/75 for val in group)) for group in coeff)
            self.assertAlmostEqual(trace_distance(a,b),.10)
            self.assertAlmostEqual(X@a@X,.76)
            self.assertAlmostEqual(Y@b@Y,.64)
            item=(a,b)[idx]
            self.assertAlmostEqual(X@item@X+Y@item@Y,1.30)
            self.assertAlmostEqual(coeff[idx][0]/75,.2)
        for start in (0,1):
            for debit in (0,.02,.05,.06):
                p,q=[float(value)-debit for value in v.OBS['preparations'][start]['values']]
                score=4*(p+q-1.25)
                for d in (0,score/8,score/4):
                    u=score-2*sqrt(3)*d
                    x,y=((4*j-1-2*u)/3 for j in (p,q))
                    a,b=mix(u,x,1-x-u),mix(u,1-y-u,y)
                    self.assertAlmostEqual(trace_distance(a,b),d)
                    self.assertAlmostEqual(X@a@X,p)
                    self.assertAlmostEqual(Y@b@Y,q)
                    mid=(a+b)/2
                    self.assertAlmostEqual(4*(X@mid@X+Y@mid@Y-1.25),u)
        alt=sqrt(.66)*Y-sqrt(.34/3)*(2*D+Y)
        self.assertAlmostEqual(alt@alt,1)
        self.assertAlmostEqual((Y@alt)**2,.66)
        self.assertAlmostEqual(concurrence(partial(projector(alt),0,3)),.32)
        self.assertGreater(concurrence(partial(projector(alt),0,2)),.66)

    def test_cap_feasibility(self):
        # P=1 fixes X. Perpendicular projection can attain distance 1/4
        # with Q=1/2, strictly less than restricting both inputs to be pure.
        self.assertEqual(v.minimum_drift(Q(1),Q(1,2),Q(1,4))["method"],"perpendicular projection")
        self.assertTrue(v.minimum_drift(Q(1),Q(1,2),Q(1,4))["compatible"])
        self.assertFalse(v.minimum_drift(Q(1),Q(1,2),Q(1,4)-Q(1,10**45))["compatible"])
        self.assertEqual(v.drift_frontier(Q(1),Q(1),Q('.86'))["status"],"inconsistent")
        self.assertEqual(v.drift_frontier(Q(1),Q(1),Q('.87'))["status"],"both split possible")
        # Independent Bloch-ball construction. Test both regimes near
        # hundreds of different active thresholds, including reversed roles.
        x=np.array([1.,0.])
        y=np.array([-.5,sqrt(.75)])
        rng=np.random.default_rng(51189)
        counts={"both rims":0,"perpendicular projection":0}
        for _ in range(400):
            p=float(rng.uniform(.75001,1))
            r=(sqrt(p)+sqrt(3*(1-p)))**2/4
            q=float(rng.uniform(r,p))
            a=np.array([2*p-1,2*sqrt(p*(1-p))])
            b=a+(2*q-1-y@a)*y
            if b@b>1:
                b=(2*q-1)*y+2*sqrt(q*(1-q))*np.array([y[1],-y[0]])
            expected=np.linalg.norm(a-b)/2
            self.assertAlmostEqual((1+x@a)/2,p)
            self.assertAlmostEqual((1+y@b)/2,q)
            for sign in (-1,1):
                m=v.minimum_drift(Q(str(q)),Q(str(p)),Q(str(max(0,expected+1e-9*sign))))
                self.assertEqual(m["compatible"],sign==1,(p,q,expected,m))
                self.assertAlmostEqual(float(m["interval"][0]),expected,9)
                counts[m["method"]]+=1
        self.assertGreater(min(counts.values()),25)

    def test_published_rows(self):
        rows=v.OBS["preparations"]
        self.assertEqual([a["values"] for a in rows],[["0.78","0.66"],["0.72","0.66"],["0.13","0.21"]])
        t=v.sensitivity(Q(0))["from-x"]
        self.assertEqual(t["separate"]["decrease_lower"],"0.2700000000")
        self.assertEqual(t["aligned"]["decrease_lower"],"0.3330305114")
        self.assertEqual(t["aligned"]["after"]["aligned"]["outside_spin_zero_lower"],"0.3263638447")
        self.assertEqual(t["aligned"]["before"]["aligned"]["phase_window_required_for_equal_exchange"],
                         "0.2917299829")
        t=v.sensitivity(Q(".02"))["from-x"]
        self.assertEqual([a["weight_lower"] for a in t["profiles"]],
                         ["0.600000000000","0.476393202250","0.087689437438"])
        for e,name in [(".095","from-x"),(".065","from-y")]:
            self.assertFalse(v.sensitivity(Q(e))[name]["profiles"][0]["excluded"])
            self.assertTrue(v.sensitivity(Q(e)-Q(".000001"))[name]["profiles"][0]["excluded"])

    def test_calibration_and_input_types(self):
        self.assertEqual(v.correct((Q(".81"),Q(".85")),Q(".05"),Q(".10"),Q(0),Q(".02"))[0],Q(".78"))
        for name in ("transfer","pair-counts"):
            d=json.loads((ROOT/"examples"/(name+".json")).read_text())
            r=analyze_input(d)
            verify_input(d,r)
            self.assertEqual(r["status"],"decrease")
            self.assertRaises(ValueError,verify_input,d,None)
            self.assertRaises(ValueError,verify_input,d,{**r,"status":"unresolved"})
            self.assertRaises(ValueError,analyze_input,{**d,"sites":["q"]*4})
            self.assertRaises(ValueError,analyze_input,{**d,"model":"blind"})
        d['before']['horizontal']['joint']=True
        self.assertRaises(ValueError,analyze_input,d)
        self.assertRaises(ValueError,v.correct,(Q(-1),Q(0)),Q(0),Q(0),Q(0),Q(0))

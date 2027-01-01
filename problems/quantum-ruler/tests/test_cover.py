"""Matrix cross-checks for the alternating perfect-matchings theorem."""
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations
from math import sqrt
from pathlib import Path
import json
from unittest import TestCase
from unittest.mock import patch

import numpy as np

from quantum_ruler import cover as c
from quantum_ruler.contracts import analyze_input,verify_input

EXAMPLES=Path(__file__).resolve().parents[1]/"examples"


def dimers(d,m,offset,random=None):
    # Direct tensor product, then restore physical site order.
    state=1
    for k in range(m):
        bell=np.eye(d)
        if random is not None:
            a=random.normal(size=(d,d))+1j*random.normal(size=(d,d))
            bell=np.linalg.qr(a)[0]
        state=np.kron(state,(bell/sqrt(d)).ravel())
    shape=(d,)*(2*m)
    return np.moveaxis(state.reshape(shape),range(2*m),[(i+offset)%(2*m) for i in range(2*m)]).ravel()


def matrix(v,d,m,cut):
    other=[i for i in range(2*m) if i not in cut]
    return v.reshape((d,)*(2*m)).transpose((*cut,*other)).reshape(d**len(cut),-1)


def cuts(m):
    for k in range(1,m+1):
        for idx in combinations(range(2*m),k):
            if k<m or 0 in idx:
                yield idx


def reconstruct(d,m,rank,u):
    x,y=dimers(d,m,0),dimers(d,m,1)
    if rank is None:
        short=y
    else:
        # Select rank Bell directions of the first dimer, always
        # including the identity. Only rank one is used on larger rings.
        basis=[np.eye(d).ravel()/sqrt(d)]
        if d==2 and m==2:
            basis.extend([np.array([0,1,1,0])/sqrt(2),np.array([1,0,0,-1])/sqrt(2)])
        a=np.array(basis[:rank])
        short=(a.T@a@y.reshape(d*d,-1)).ravel()
    z=x+u*(short-np.vdot(x,y)*x)
    return z/np.linalg.norm(z)


class Covers(TestCase):
    def test_every_cut_of_small_cycles(self):
        # Evaluate singular values of all candidate cuts. No solution
        # states, overlap values or axes are read from the certificate.
        rng=np.random.default_rng(5740)
        for d,m in ((2,2),(2,3),(2,4),(3,2),(3,3)):
            g=Q(1,d**(m-1))
            for tilted in (False,True):
                x,y=[dimers(d,m,j,rng if tilted else None) for j in (0,1)]
                self.assertLessEqual(abs(np.vdot(x,y)),float(g)+2e-14)
                for t in (Q(1,9),Q(7,10),Q(1)):
                    rset=(1,2,3) if (d,m)==(2,2) else (1,)
                    bounds=[float(c._support(g,Q(j,d*d),t)[1]) for j in rset]
                    vals=[0.]*len(rset)
                    for beta in (0,.08,.31,.57,.8,1):
                        for phase in (1,1j,-1):
                            w=sqrt(1-beta)*x+phase*sqrt(float(t)*beta)*y
                            for cut in cuts(m):
                                sig=np.linalg.svd(matrix(w,d,m,cut),compute_uv=False)**2
                                for j in rset:
                                    k=1 if len(cut)==1 else min(j,2) if m==d==2 and cut==(0,2) else j
                                    vals[j-1]=max(vals[j-1],sum(sig[:k]))
                    for r,z in enumerate(vals,1):
                        self.assertLessEqual(z,bounds[r-1]+2e-13)

    def test_saturating_directions(self):
        for d,m in ((2,2),(2,3),(2,4),(2,6),(3,2),(3,3),(4,2)):
            x,y=dimers(d,m,0),dimers(d,m,1)
            g=Q(1,d**(m-1))
            for rank in ((1,2,3,None) if (d,m)==(2,2) else (1,None)):
                a=Q(1) if rank is None else Q(rank,d*d)
                for t in (Q(1,100),Q(1,4),Q(7,10),Q(1)):
                    u=c._rate(g,a,t)
                    state=reconstruct(d,m,rank,float(u))
                    p,q=abs(x@state)**2,abs(y@state)**2
                    if rank is not None:
                        self.assertEqual(np.linalg.matrix_rank(matrix(state,d,m,(0,1)),tol=1e-10),rank)
                    self.assertAlmostEqual(float(c._support(g,a,t)[1]),p+float(t)*q,11)
                    np.testing.assert_allclose([p,q],list(map(float,c._point(g,a,u))),atol=1e-13,rtol=0)

    def test_quantum_boundary(self):
        self.assertEqual(c.compute(2,2,Q(1),Q(1,4))["status"],"unresolved")
        self.assertEqual(c.compute(2,2,Q(1),Q(".2500000001"))["status"],"inconsistent")
        self.assertEqual(c.compute(2,2,Q(3,4),Q(3,4))["profiles"][0]["weight_lower"],"1.000000000000")
        x,y=c._point(Q(1,2),Q(1),Q(1,3))
        result=c.compute(2,2,x,y)
        for item in result["profiles"]:
            self.assertEqual(item["certificate"]["mode"],"exposed quantum boundary")
            self.assertEqual(item["weight_lower"],"1.000000000000")
        self.assertEqual(c.compute(2,2,x,y+Q("1e-15"))["status"],"inconsistent")
        self.assertEqual(c.compute(2,2,Q(1),Q(0))["status"],"unresolved")
        self.assertEqual(c.compute(3,2,Q("0.84"),Q("0.111"))["status"],"unresolved")
        # A mixture of the two dimer products with a large first
        # coefficient already reaches both of these lower bounds.
        control=c.compute(2,2,Q(".995"),Q(".254"))
        self.assertEqual(control["status"],"unresolved")
        # At rank two the balanced support misses an asymmetric exclusion.
        out=c.compute(2,2,Q(".995"),Q(".312"))
        r=out["profiles"][1]
        self.assertLess(Q("1.307"),Q(r["sum_ceiling"]))
        self.assertTrue(r["excluded"])
        self.assertGreater(Q(r["weight_lower"]),Q(".926"))

    def test_constructed_mixtures(self):
        for m,p,q in [(2,".78",".66"),(2,".72",".66"),(2,".995",".312"),(2,".86",".60"),
                      (3,".62",".58"),(4,".55",".55")]:
            x,y=dimers(2,m,0),dimers(2,m,1)
            got=c.compute(2,m,Q(p),Q(q))
            self.assertNotEqual(got["status"],"inconsistent")
            for j,item in enumerate(got["profiles"],1):
                t=item["certificate"]
                if t["mode"]!="mixture":
                    continue
                low=float(item["weight_lower"])
                high=float(item["weight_upper"])
                self.assertLessEqual(high-low,2.01e-12)
                w,k,u,v=[float(Q(t[key])) for key in ("weight","reversed_fraction","restricted_ratio","free_ratio")]
                n=reconstruct(2,m,j,u)
                n2=n.reshape((2,)*(2*m)).transpose([2*m-1,*range(2*m-1)]).ravel()
                z=reconstruct(2,m,None,v)
                for target,floor in ((x,p),(y,q)):
                    hit=(1-w)*((1-k)*abs(target@n)**2+k*abs(target@n2)**2)+w*abs(target@z)**2
                    self.assertGreaterEqual(hit,float(floor)-5e-13)
                if m==2 and w>1e-10:
                    for cut in cuts(m):
                        need=2 if len(cut)==1 else min(j+1,3) if cut==(0,2) else j+1
                        self.assertGreaterEqual(np.linalg.matrix_rank(matrix(z,2,m,cut),tol=1e-10),need)

    def test_certificates_without_search(self):
        for name in ("cover","skew","eight"):
            data=json.loads((EXAMPLES/(name+".json")).read_text())
            report=analyze_input(data)
            with patch.object(c,"_search",side_effect=AssertionError("reran the search")):
                verify_input(data,report)
                for bad in (None,False,{},[],{"profiles":[{}]}):
                    with self.assertRaises((ValueError,KeyError,TypeError)):
                        verify_input(data,bad)
                altered=deepcopy(report)
                altered["profiles"][0]["weight_lower"]="1"
                self.assertRaises(ValueError,verify_input,data,altered)
                altered=deepcopy(report)
                altered["profiles"][0]["certificate"]["weight"]="0"
                self.assertRaises(ValueError,verify_input,data,altered)
                altered=deepcopy(report)
                altered["profiles"][0]["certificate"]["direction"]="0"
                self.assertRaises(ValueError,verify_input,data,altered)
        self.assertEqual(report["profiles"][0]["weight_lower"],"0.761257411327")
        self.assertEqual(report["cycle"],list("12345678"))

    def test_precision_extremes(self):
        edge=(1+Q(1,2**249))/2
        r=c.compute(2,250,edge,edge)
        self.assertEqual(r["profiles"][0]["weight_lower"],"1.000000000000")
        self.assertEqual(r["profiles"][0]["certificate"]["mode"],"exposed quantum boundary")
        # With one ground-state overlap this close to one, the two
        # supporting caps only separate in very late decimal places.
        x=1-Q(1,10**60)
        y=Q(1,4)+Q(3,4*10**30)
        result=c.compute(2,2,x,y)
        self.assertEqual(result,c.compute(2,2,x,y,[r["certificate"] for r in result["profiles"]]))
        self.assertGreater(Q(result["profiles"][0]["weight_lower"]),Q(".7499999"))
        self.assertLess(Q(result["profiles"][0]["weight_upper"]),Q(".7500001"))
        tiny=Q(".625000000000001")
        row=c.compute(2,2,tiny,tiny)["profiles"][0]
        self.assertEqual(row["weight_lower"],"0.000000000000")
        self.assertTrue(row["excluded"])
        self.assertEqual(Q(row["positive_lower_below_display_resolution"]),Q("8e-15"))

    def test_pairing_guards(self):
        d=json.loads((EXAMPLES/"eight.json").read_text())
        bad=deepcopy(d)
        bad["matchings"][1]=[["2","3"],["4","1"],["6","7"],["8","5"]]
        self.assertRaises(ValueError,analyze_input,bad)
        for k,v in (("dimension",1),("dimension",True),("matchings",d["matchings"][:1])):
            self.assertRaises(ValueError,analyze_input,{**d,k:v})
        for k,v in (("false_positive_cap","1"),("reported_lower","1.01"),("additional_debit","-.01")):
            bad=deepcopy(d)
            bad["directions"][0][k]=v
            self.assertRaises(ValueError,analyze_input,bad)
        self.assertEqual(c.lower_signal(Q(".81"),Q(".05"),Q(".02")),Q(".78"))
        # No rank or weight can be inferred from inconsistent inputs.
        for z in d["directions"]:
            z["reported_lower"]="1"
        out=analyze_input(d)
        self.assertEqual(out["profiles"],[])
        self.assertEqual(out["status"],"inconsistent")
        self.assertRaises(ValueError,verify_input,d,{**out,"status":"excluded"})

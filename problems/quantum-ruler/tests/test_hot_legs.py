"""Independent discrete and finite-dimensional checks of the whole-cut proof."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
import json
from math import exp,factorial
from pathlib import Path
from unittest import TestCase

import numpy as np

from quantum_ruler import hot_legs as h


def _growth(steps):
    # Count choices of a physical edge on an infinite leg, not of a
    # precomputed interval weight. Edges commute past disjoint support.
    states={(0,0,0,0):1}
    table=[]
    for _ in range(steps+1):
        totals=Counter()
        nxt=Counter()
        for loc,count in states.items():
            l,r,s,t=loc
            totals[max(l,s)+max(r,t)]+=count
            for k in (0,2):
                for edge in range(-loc[k]-1,loc[k+1]+1):
                    u=list(loc)
                    u[k]=max(u[k],-edge)
                    u[k+1]=max(u[k+1],edge+1)
                    nxt[tuple(u)]+=count
        table.append(totals)
        states=nxt
    return table


def _integrate(x,t,order):
    u,w=np.polynomial.legendre.leggauss(48)
    weights=w/2
    vals=[]
    for sign in (1,-1):
        a=np.expm1(sign*x*(u+1)/4)
        cumul=np.cumsum([a**i/factorial(i) for i in range(order)],axis=0)
        f=cumul**2
        f[1:]-=cumul[:-1]**2
        vals.append(t*np.array([np.sum(f[:i+1]*f[i::-1],axis=0)@weights for i in range(order)]))
    return vals[0],(vals[0]-vals[1])/2


def _activity_subsets(n,single,odd,periodic):
    """Enumerate all occupied-interval subsets, summing multiplicity
    analytically. A long interval on a ring is one full-support event."""
    activity=Counter()
    removed=Counter()
    for length,val in enumerate(single,1):
        for j in range(n if periodic else max(0,n-length+1)):
            mask=sum(1<<k for k in {(j+b)%n for b in range(length)})
            activity[mask]+=val
            removed[mask]+=odd[length-1]
    weights=Counter()
    keys=list(activity)
    for k in range(1,len(keys)+1):
        for choice in combinations(keys,k):
            group=choice[0]
            for _ in range(k):
                for v in choice:
                    if v&group:
                        group|=v
            if not all(v&group for v in choice):
                continue
            a=1.
            for v in choice:
                a*=np.expm1(activity[v])
            weights[group]+=a
    for v,a in removed.items():
        weights[v]-=a
    return weights


def _place(a,ids,n):
    """Embed a matrix acting on a subset of qubits."""
    order=list(ids)+[i for i in range(n) if i not in ids]
    perm=list(np.argsort(order))
    full=np.kron(a,np.eye(2**(n-len(ids))))
    return full.reshape([2]*(2*n)).transpose(perm+[n+i for i in perm]).reshape(full.shape)


def _exp_hermitian(a):
    w,u=np.linalg.eigh(a)
    return (u*np.exp(w))@u.conj().T


def _partial_transpose(a,m):
    s=2**m
    return a.reshape((s,s,s,s)).transpose(0,3,2,1).reshape(a.shape)


def _matrices(n,periodic):
    # A full Gibbs calculation on every subgraph. A complex rung
    # orientation and local fields remove spin-rotation symmetry.
    x=np.array([[0,1],[1,0]],complex)
    z=np.diag([1,-1])
    y=np.array([[0,-1j],[1j,0]])
    d=sum(np.kron(a,a) for a in (x,y,z))/4
    dm=(np.kron(x,y)-np.kron(y,x))/4
    beta=1/(.086173*46.1)
    dim=2**(2*n)
    identities=np.eye(dim,dtype=complex)
    connected={}
    full={0:identities}
    indices=range(n)
    for mask in range(1,2**n):
        sites=[i for i in indices if mask&(1<<i)]
        m=len(sites)
        index={site:i for i,site in enumerate(sites)}
        a,b=(np.zeros((4**m,4**m),complex) for _ in range(2))
        for i,site in enumerate(sites):
            following=(site+1)%n
            if following in sites and (following or periodic):
                # The physical couplings must be identical on a shared
                # bond, even when removing sites changes matrix strides.
                for leg,off in enumerate((0,m)):
                    term=1.12*d+(-1)**(leg+site)*.22*dm+.06*np.kron(z,np.eye(2))
                    assert np.ptp(np.linalg.eigvalsh(term))<=1.48
                    a+=_place(term,[i+off,index[following]+off],2*m)
            b+=_place(.62*d+.1*np.kron(y,z),[i,i+m],2*m)
        pre=_exp_hermitian(beta*a/2)
        r=pre@_exp_hermitian(-beta*(a+b))@pre
        full[mask]=_place(r,sites+[n+i for i in sites],2*n)
        first=mask&(-mask)
        c=full[mask]-full[mask^first]
        for sub,p in connected.items():
            if sub&mask==sub and sub&first:
                c=c-p@full[mask^sub]
        connected[mask]=c
    return connected,full


class HotLegs(TestCase):
    def test_nested_growth(self):
        # Compare integer counts at every degree using a formal expansion
        # independent of the moments routine.
        for k,tally in enumerate(_growth(9)):
            # Number of surjections onto j ordered labels divided by k!
            # is the coefficient of (exp(s)-1)^j at degree k.
            from math import comb
            for r in range(k+2):
                total=sum(c*sum((-1)**(j-i)*comb(j,i)*i**k for i in range(j+1))
                          for j,c in enumerate(h._footprint(r)))
                self.assertEqual(total,tally[r],(k,r))

    def test_series(self):
        x,t=Q("0.3726"),Q(".1586")
        exact,odd=h._activities(x,t)
        s,a=_integrate(float(x),float(t),h.ORDER)
        for j in range(h.ORDER):
            self.assertGreaterEqual(float(exact[j])+1e-14,s[j])
            self.assertLessEqual(float(odd[j]),a[j]+1e-14)
        for temp,yes in [("1.5",False),("46",False),("46.1",True),("50",True),("110",True)]:
            row=h.dimpy(Q(temp))
            self.assertEqual(row["status"]=="leg separable",yes)
            if not yes:
                continue
            x=float(row["dimensionless_leg_width"])
            t=float(row["dimensionless_rung_cost"])
            m=row["proof"]
            sx,odd=_integrate(x,t,28)
            z=1.7
            q=np.exp(np.cumsum(sx))
            b=(q[-1]-q)*np.cumprod(np.r_[1.,q[:-1]])
            grid=np.arange(1,len(q)+1)
            y=b@z**grid
            dy=(b*grid)@z**(grid-1)
            total=1-z+(q[-1]*z-1)/(1-y)-odd@z**grid
            deriv=-1+q[-1]/(1-y)+(q[-1]*z-1)*dy/(1-y)**2-(odd*grid)@z**(grid-1)
            for name,actual in [("interval_sum_upper",total),("marked_sum_upper",deriv)]:
                self.assertGreaterEqual(float(m[name])+1e-9,actual)
                self.assertLess(float(m[name])-actual,2e-6)

    def test_periodic_and_open_expansions(self):
        row=h.dimpy(Q("46.1"))
        x,t=float(row["dimensionless_leg_width"]),float(row["dimensionless_rung_cost"])
        vals,odd=_integrate(x,t,28)
        for n,periodic in ((3,True),(4,True),(4,False)):
            weights=_activity_subsets(n,vals,odd,periodic)
            self.assertLess(sum(v*1.7**(k.bit_count()-1) for k,v in weights.items() if k&1),1)
            # Exact inclusion/exclusion identity with scalar markers.
            partition={0:1.}
            marked={0:1.}
            for mask in range(1,2**n):
                i=mask&(-mask)
                groups=[k for k in weights if k&i and k&mask==k]
                q=partition[mask^i]-sum(weights[k]*partition[mask^k] for k in groups)
                partition[mask]=q
                self.assertGreater(q,0)
                marked[mask]=marked[mask^i]+sum(weights[k]*marked[mask^k] for k in groups)
                direct=0.
                for length,val in enumerate(vals,1):
                    for j in range(n if periodic else max(0,n-length+1)):
                        if all(mask&(1<<((j+b)%n)) for b in range(length)):
                            direct+=val
                # The partition before subtracting isolated odd terms
                # bounds the positive partition after subtraction.
                self.assertLessEqual(marked[mask],exp(direct)+1e-13)
            if n<=4:
                clusters,full=_matrices(n,periodic)
                for mask,g in clusters.items():
                    self.assertLess(np.linalg.norm(g-g.conj().T),1e-10)
                    self.assertLessEqual(np.max(np.abs(np.linalg.eigvalsh(g))),weights[mask]+1e-10)
                    self.assertLessEqual(np.max(np.abs(np.linalg.eigvalsh(_partial_transpose(g,n)))),weights[mask]+1e-10)
                self.assertGreater(np.min(np.linalg.eigvalsh(_partial_transpose(full[2**n-1],n))),0)

    def test_combined_edge_width(self):
        # Two columns with 20 copies of -.74 ZZ on each leg and a
        # -.63 XX first rung. Conditioning the two spectators on up
        # is local to the legs and cannot create entanglement across them.
        x=np.array([[0.,1.],[1.,0.]])
        z=np.diag([1.,-1.])
        block=-14.8*(np.kron(z,np.eye(2))+np.kron(np.eye(2),z))-.63*np.kron(x,x)
        unnormalized=_exp_hermitian(-block/(46.1*.086173))
        self.assertLess(min(np.linalg.eigvalsh(_partial_transpose(unnormalized,1))),-17.)
        def test_width(w):
            return h.check(Q("46.1"),Q(w),Q(".63"),periodic=False)["status"]
        self.assertEqual(test_width("1.48"),"leg separable")
        self.assertEqual(test_width("29.6"),"open")

    def test_contract(self):
        p=Path(__file__).resolve().parents[1]/'examples/hot-legs.json'
        data=json.loads(p.read_text())
        record=h.hot_report(data)
        h.hot_report(data,record)
        self.assertEqual(record['status'],'leg separable')
        self.assertRaises(ValueError,h.hot_report,data,{**record,'periodic':False})
        self.assertRaises(ValueError,h.hot_report,data,None)
        self.assertRaises(ValueError,h.hot_report,{**data,'periodic':1})
        self.assertRaises(ValueError,h.hot_report,{**data,'argument':'1'})
        self.assertRaises(ValueError,h.hot_report,{**data,'temperature_floor_K':'0'})
        self.assertEqual(h.check(Q(1),Q(0),Q(0))["status"],"leg separable")
        self.assertEqual(h.check(Q(1),Q(1),Q(1))["status"],"open")

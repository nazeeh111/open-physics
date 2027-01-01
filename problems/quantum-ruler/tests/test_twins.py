"""Constructive non-identifiability checks. No microscopic fit is inferred."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import cos,exp,log,pi,sin,sqrt
from pathlib import Path
import unittest

import numpy as np

from quantum_ruler.twins import _boltzmann,endpoint_state,band,encoded
from quantum_ruler.spectra import read_json,compile_input

I=np.eye(2)
x=np.array([[0,1],[1,0]])/2
y=np.array([[0,-1j],[1j,0]])/2
z=np.diag([1,-1])/2


def local(n,b,s):
    p=np.eye(1)
    for j in range(n):
        p=np.kron(p,s if j==b else I)
    return p


def total_spin(n,group):
    return [sum(local(n,k,p) for k in group) for p in (x,y,z)]


def swap(n,i,j):
    return np.eye(1<<n).reshape([2]*(2*n)).swapaxes(i,j).reshape((1<<n,)*2)


def low_energy(sites):
    return np.real_if_close(sum(x@x for x in total_spin(4,sites)))


def assembled():
    """Matrices before switching partners in the four-block example."""
    a,b,c=swap(4,0,1),swap(4,1,2),swap(4,2,0)
    e=np.eye(16)
    xx=(b-c)/sqrt(3)
    zz=(2*a-b-c)/3
    p=e-(a+b+c)/3
    j2=low_energy(range(4))
    h=(np.kron(j2,e)+np.kron(e,j2))/2-np.kron(xx,xx)-np.kron(zz,zz)
    return h,xx,zz,p


class Endpoints(unittest.TestCase):
    def test_actual_four_sites(self):
        e=np.eye(16)
        p=low_energy([0,1])/2
        q=low_energy([2,3])/2
        j2=low_energy(range(4))
        five=j2@(j2-2*e)/24
        prod=p@q
        self.assertAlmostEqual(np.trace(five),5)
        self.assertAlmostEqual(np.trace(prod),9)
        theta=.1*.08617333262
        h=.33*(p+q-2*prod)+theta*log(30)*prod+1.55*(prod-five)
        ene,v=np.linalg.eigh(h)
        boltz=np.exp(-ene/theta)
        prob=boltz/sum(boltz)
        rho=(v*prob)@v.T
        # PPT is a consistency check. The separable decomposition is analytic.
        self.assertGreater(np.linalg.eigvalsh(rho.reshape([4]*4).transpose(0,3,2,1)
                                              .reshape(16,16)).min(),-1e-13)
        bands=[]
        for sign,energy in [(1,1.55),(-1,.33)]:
            op=sum(c*local(4,i,z) for i,c in enumerate((1,sign,-1,-sign)))/2
            actual=v.T@op@v
            flag=np.abs(np.abs(ene[:,None]-ene[None,:])-energy)<1e-9
            bands.append(np.sum(prob[:,None]*flag*abs(actual)**2))
        r=endpoint_state()
        for b,name in zip(bands,('q0_mass','qpi_mass')):
            lo,hi=map(float,r[name])
            self.assertTrue(lo<=b<=hi)
        self.assertAlmostEqual(bands[1]/bands[0],18)
        response=read_json(Path("examples/unknown.json"))
        rows,limits,_,_=compile_input(response)
        # FFT quadrature has weight 1/2 per q. Residual cells take all other signal.
        masses=[bands[0]/2,bands[1]/2]
        totals=[]
        for parity in (-1,1):
            total=0.
            for qsign in (1,-1):
                coefficients=(1,qsign,parity,parity*qsign)
                component=sum(c*local(4,i,z) for i,c in enumerate(coefficients))/2
                # Trace over *all* final states, including elastic weight.
                total+=np.trace(rho@component@component)/2
            totals.append(total)
        cell=np.array(masses+[totals[0]-sum(masses),totals[1]])
        np.testing.assert_allclose(cell,[1/84,3/14,1/84,11/42],atol=1e-12,rtol=0)
        self.assertAlmostEqual(cell.sum(),.5)
        self.assertTrue(np.all(cell>=0))
        self.assertTrue(np.all(np.array(rows,dtype=float)@cell<=np.array(limits,dtype=float)+1e-10))
        self.assertLess(float(r["coefficient_for_unknown_json"][1]),6.49)

    def test_fourier_probabilities(self):
        for n in [8,10,32,64]:
            calc=band(n)
            for row in calc["dispersion"]:
                q=pi*float(Q(row["q_over_pi"]))
                e=sqrt(.33**2*sin(q/2)**2+1.55**2*cos(q/2)**2+2.27**2*sin(q)**2)
                p=(1+1.42*(1-cos(q)))/(16*e)
                for field,v in [('energy_meV',e),('bright_probability',p)]:
                    lo,hi=map(float,row[field])
                    self.assertTrue(lo-1e-13<=v<=hi+1e-13)
        self.assertLess(Q(band()["extra_positive_mass_per_mode_upper"]),Q("1.2e-14"))
        self.assertRaises(ValueError,band,7)

    def test_phase_mixture(self):
        # Bright eigenvectors are superpositions on the two legs. The diagonal
        # populations of the double-excited sectors are essential to separability.
        vac=np.array([1.,0.,0.])
        for sign in [1,-1]:
            for u in (np.array([0.,1.,0.]),np.array([0.,.6j,.8])):
                for t in [.08,.91]:
                    e=(np.kron(u,vac)+sign*np.kron(vac,u))/sqrt(2)
                    vs=[np.kron(vac,vac),e,np.kron(u,u)]
                    q=sum(c*np.outer(z,z.conj()) for z,c in zip(vs,[1,2*t,t*t]))
                    actual=np.zeros_like(q,dtype=complex)
                    for phase in [1,1j,-1,-1j]:
                        vec=np.kron(vac+phase*sqrt(t)*u,vac+sign*phase*sqrt(t)*u)
                        actual+=np.outer(vec,vec.conj())/4
                    np.testing.assert_allclose(actual,q,atol=1e-14)

    def test_fourier_subspaces(self):
        n=8
        ket=np.eye(1<<n)
        mask=(1<<n)-1
        vectors=[]
        # Work in a single leg x basis to test orthogonality and oscillator weights.
        for j in range(n):
            ph=np.exp(2j*pi*j*np.arange(n)/n)/sqrt(n)
            a=sum(ph[t]*ket[1<<t] for t in range(n))
            b=sum(ph[t]*ket[sum(1<<((t+k)%n) for k in range(3))] for t in range(n))
            p=(j+1)/(n+2)
            w=sqrt(p)*a+sqrt(1-p)*b
            self.assertAlmostEqual(abs(np.vdot(w,a))**2,p)
            vectors.extend([w,w[::-1]])
        gram=np.array(vectors)@np.array(vectors).conj().T
        np.testing.assert_allclose(gram,np.eye(2*n),atol=1e-13)
        for e in map(Q,(".10",".33","1.55","4")):
            self.assertLessEqual(exp(-float(e)/.008617333262),float(_boltzmann(e,Q(".10"))))

    def test_cycle_code(self):
        # Check every bipartition of a 10-cycle, plus every two-site marginal.
        n=10
        amp=np.arange(1<<n)
        bits=(amp[:,None]>>np.arange(n))&1
        phases=(-1)**np.sum(bits*np.roll(bits,1,axis=1),axis=1)
        v=phases/(2**(n/2))
        w=v*(-1)**bits.sum(axis=1)
        for k in range(1,n//2+1):
            for pos in combinations(range(n),k):
                rest=sorted(set(range(n))-set(pos))
                def decompose(z):
                    return z.reshape([2]*n).transpose(*pos,*rest).reshape(1<<k,-1)
                u,t=map(decompose,[v,w])
                local=u@u.T
                if k==1:
                    np.testing.assert_allclose(local,I/2,atol=1e-12)
                    np.testing.assert_allclose(u@t.T,0,atol=1e-12)
                else:
                    self.assertLessEqual(np.linalg.eigvalsh(local)[-1],.25+1e-12)
                if k==2:
                    np.testing.assert_allclose(local,np.eye(4)/4,atol=1e-12)


class Tetrahedra(unittest.TestCase):
    def test_swap_algebra(self):
        h,a,b,p=assembled()
        for z0 in (a,b,p):
            np.testing.assert_allclose(z0@z0,p,atol=1e-12)
        np.testing.assert_allclose(a@b+b@a,0,atol=1e-12)
        self.assertEqual(round(np.trace(p)),8)
        for s in total_spin(4,range(4)):
            for op in [np.kron(s,np.eye(16)),np.kron(np.eye(16),s)]:
                np.testing.assert_allclose(op@h-h@op,0,atol=1e-12)

    def test_partition_and_witness(self):
        h,a,b,p=assembled()
        w,u=np.linalg.eigh(h)
        self.assertEqual(np.count_nonzero(abs(w+2)<1e-8),1)
        self.assertLess(np.max(abs(w-np.round(w))),1e-10)
        corr=np.kron(a,a)+np.kron(b,b)
        pp=np.kron(p,p)
        for r in (Q(1,3),Q(1,2),Q(3,5),Q(2,3),Q(1)):
            boltz=float(r)**w
            rho=(u*(boltz/sum(boltz)))@u.T
            t=encoded(r)
            self.assertAlmostEqual(np.sum(rho*pp),float(Q(t["doublet_probability"])))
            self.assertAlmostEqual(np.sum(rho*(corr-pp)),float(Q(t["bond_test_margin"])))
            pt=rho.reshape([16]*4).transpose(0,3,2,1).reshape(256,256)
            self.assertEqual(np.linalg.eigvalsh(pt).min()<-1e-10,t["cross_matching"]=="entangled")

    def test_dynamic_cross_spectrum(self):
        h,_,_,_=assembled()
        eig,U=np.linalg.eigh(h)
        freq=np.rint(eig[None,:]-eig[:,None]).astype(int)
        # Degenerate lines have to be summed before comparing with zero.
        for r in [.4,.85]:
            b=r**eig
            left=U.T@np.kron(local(4,0,z),np.eye(16))@U
            for i in range(4):
                right=U.T@np.kron(np.eye(16),local(4,i,z))@U
                mass=left*right.T*(b/sum(b))[:,None]
                for f in np.unique(freq):
                    self.assertAlmostEqual(mass[freq==f].sum(),0,places=12)

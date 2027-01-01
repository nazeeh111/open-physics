"""Independent dense spin tests of the two-sided cut witness."""
from copy import deepcopy
from fractions import Fraction as Q
from math import comb
import unittest

import numpy as np

from quantum_ruler import cut
from quantum_ruler.contracts import analyze_input, verify_input


PAULI=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex)


def sites(n):
    return np.array([[np.kron(np.kron(np.eye(2**i),p/2),np.eye(2**(n-i-1)))
                      for p in PAULI] for i in range(n)])


def singlet(a):
    # In the computational basis each symmetric Dicke component has equal
    # amplitudes on bit strings with the same Hamming weight.
    v=np.zeros(4**a)
    for i in range(4**a):
        if i.bit_count()==a:
            b=(i>>a).bit_count()
            v[i]=(-1)**b/comb(a,b)
    return v/np.linalg.norm(v)


def mean(A,v):
    return np.einsum('i,...ij,j->...',v.conj(),A,v)


def variance(A,v):
    return (np.abs(A@v)**2).sum()-(np.abs(mean(A,v))**2).sum()


class Cut(unittest.TestCase):
    def test_strict_thresholds(self):
        for p in [1,2,3]:
            for k in range(31):
                x=cut.ceiling(k,p)
                self.assertEqual(cut.invert(x,p),k)
                self.assertEqual(cut.invert(x+Q(1,10**12),p),k+1)
        self.assertEqual(cut.ceiling(2,3),Q(8,3))
        for k,p in ((0,0),(1,True),(-1,2),(2,4)):
            with self.assertRaises(ValueError):
                cut.ceiling(k,p)

    def test_transfer_all_matrices(self):
        rng=np.random.default_rng(1237)
        # The second system need not be a qubit. Compare every matrix
        # element of the conditional observable on a five-level partner.
        for weight in (0,.01,.19,.5,.81,.95,1):
            u=np.linalg.qr(rng.normal(size=(5,2))+1j*rng.normal(size=(5,2)))[0].T
            v=(np.sqrt([weight,1-weight])[:,None]*u).ravel()
            w=u.ravel()/np.sqrt(2)
            t=2*np.sqrt(weight*(1-weight))
            ops=[np.eye(2),*PAULI]
            probs=np.array([(1+t)**2,1-t*t,1-t*t,(1-t)**2])/4
            def pure(y):return np.outer(y,y.conj())
            alt=sum(q*pure(np.kron(p,np.eye(5))@w) for p,q in zip(ops,probs))
            on_b=np.einsum('ijkj->ik',pure(v).reshape(2,5,2,5))
            on_a=np.einsum('ijil->jl',pure(v).reshape(2,5,2,5))
            delta=pure(v)-np.kron(on_b,on_a)
            for p in PAULI:
                test=np.einsum('ij,jkil->kl',p,(alt-delta).reshape(2,5,2,5))
                self.assertLess(np.max(abs(test)),1e-13)

    def test_pure_product_blocks_random_phases(self):
        rng=np.random.default_rng(1397)
        for n in [2,3,4,5]:
            op=sites(n)
            for k in range(1,n//2+1):
                s=np.r_[np.ones(n-k),-np.ones(k)]
                for _ in range(18):
                    phase=rng.uniform(-3.15,3.15,n)
                    modes=np.stack([np.sin(phase),np.cos(phase)])
                    plus=np.einsum('rs,sijk->rijk',modes,op)
                    minus=np.einsum('rs,sijk->rijk',modes*s,op)
                    v=rng.normal(size=2**n)+1j*rng.normal(size=2**n)
                    v/=np.linalg.norm(v)
                    for p in (1,2,3):
                        delta=4*(variance(minus[:,:p],v)-variance(plus[:,:p],v))/(p*n)
                        self.assertLessEqual(delta,4*k*(n-k+p-1)/(p*n)+1e-12)

    def test_cat_sharpness(self):
        for n,k in [(3,1),(4,2),(6,1)]:
            v=np.zeros(2**n)
            x=2**k-1
            v[x]=v[(2**n-1)^x]=2**-.5
            op=sites(n)
            for p in (1,2):
                plus=op[:,-p:].sum(axis=0)
                minus=plus-2*op[-k:,-p:].sum(axis=0)
                self.assertAlmostEqual(4*(variance(minus,v)-variance(plus,v))/(n*p),
                                       4*k*(n-k)/(p*n))

    def test_dense_static_spectrum(self):
        for a in (2,3,4):
            n=2*a
            dim=2**n
            v=singlet(a)
            op=sites(n)
            A=op[:a].sum(axis=0)
            B=op[a:].sum(axis=0)
            def square(u):return sum(j@j for j in u)
            X=square(A)+square(B)
            J2=square(A+B)
            W=X@(J2-2*X/(a+2))
            expected=-a*a*(a-1)*(a-7)/(6*(a+2))
            actual=mean(W,v)/3+2*np.trace(W)/(3*dim)
            self.assertAlmostEqual(actual.real,expected)
            self.assertLess(np.max(np.abs((A+B)@v)),1e-13)
            for t in (Q(1,3),Q(1,2),Q(9,10)):
                r=float((1-t)/dim)
                q=float(t)
                f=4*q*q/(q+2*r)*variance(A-B,v)/(3*n)
                u=4*r*np.trace(J2).real/(3*n)
                record=cut.control(a,t)
                self.assertAlmostEqual(f-u,float(record["contrast_lower"]),9)
                dot=mean(sum(i@j for i,j in zip(op[0],op[-1])),v).real*q
                self.assertAlmostEqual(-dot,float(Q(record["opposite_negative_dot"])))

    def test_all_triples_same_preparation(self):
        # Evaluate the alternate ensemble independently by enumerating
        # independent axes and perfect matchings for six spins.
        from itertools import combinations,permutations,product
        a=3
        v=singlet(a)
        rho=np.outer(v,v)/3+np.eye(64)/96
        axes=[(np.eye(2)+s*p)/2 for p in PAULI for s in (-1,1)]
        def paired(z):return z^1
        def tensor(indices):
            M=np.ones((1,1))
            for j in indices:M=np.kron(M,axes[j])
            return M
        pool=range(6)
        alt=sum(tensor([i]*3+[paired(i)]*3) for i in pool)/18
        for pi in permutations(range(a)):
            for u in product(pool,repeat=a):
                alt+=tensor([*u,*(paired(u[j]) for j in pi)])*(2/3)/(6*6**3)
        delta=(rho-alt).reshape([2]*12)
        for ids in combinations(range(6),3):
            p=list(ids)+sorted(set(range(6))-set(ids))
            b=delta.transpose(p+[k+6 for k in p]).reshape(8,8,8,8)
            self.assertLess(np.max(np.abs(np.einsum('ikjk->ij',b))),1e-12)
        self.assertGreater(np.linalg.norm(rho-alt),.001)

    def test_every_static_and_dynamic_sign(self):
        for m in range(2,342):
            r=cut.hiding(m)
            a=6*m+2
            self.assertEqual(r["each_side_lower"],m+1)
            self.assertGreater(Q(r["contrast_lower"]),Q(4*m,3))
            self.assertLess(Q(r["fourth_order_witness"]),0)
            k=r['separable_marginals_through']
            if k>3:self.assertLessEqual(k*k*2**(k+1)*(4**k-1),4*(a+1-k)**2)
            k+=1
            self.assertGreater(k*k*2**(k+1)*(4**k-1),4*(a+1-k)**2)
        self.assertEqual(cut.hiding(32)["separable_marginals_through"],4)
        self.assertEqual(cut.hiding(341)["separable_marginals_through"],5)

    def test_calibration_and_exclusions(self):
        data=cut.example()
        r=analyze_input(data)
        verify_input(data,r)
        self.assertEqual(r["each_side_lower"],3)
        self.assertEqual(r["normalized_positive_contrast_lower"],'2.7975998782')
        for p,b in ((1,1),(2,2),(3,3)):
            self.assertEqual(cut.report(dict(data,axes=p))["each_side_lower"],b)
        for b in (1,2,3):
            altered=dict(r,each_side_lower=b+10)
            with self.assertRaises(ValueError):verify_input(data,altered)
        absolute=dict(mode='absolute',physical_per_unit_lower='.001',evidence='standard')
        self.assertEqual(cut.report(dict(data,calibration=absolute))['each_side_lower'],3)
        simple=dict(data,calibration=dict(mode='relative',evidence='common gain'))
        self.assertEqual(cut.report(simple)['each_side_lower'],1)
        self.assertIsNone(cut.report(simple)['normalized_positive_contrast_lower'])
        cold=dict(data,spectrum=dict(data['spectrum'],even_tail_ratio_cap=None))
        self.assertEqual(cut.report(cold)['status'],'unresolved')
        conflict=deepcopy(data)
        conflict['spectrum']['observations'][1]['bounds']=[-2,-1]
        self.assertEqual(cut.report(conflict)['status'],'inconsistent')

    def test_invalid_input(self):
        data=cut.example()
        for delta in (dict(axes=True),dict(axes='3'),dict(matched_kernel=''),dict(sides=['A','A']),
                      dict(calibration=dict(mode="period",full_period_sum_upper=0,evidence='trial')),
                      dict(assume_zero_background=True)):
            with self.assertRaises(ValueError):cut.report(dict(data,**delta))
        for supplied in (None,{},False,1,{"status":"excluded"}):
            with self.assertRaises(ValueError):cut.report(data,supplied)
        for data in cut.study()['design']:
            u=cut.target(Q(data['temp']),Q('.25'),Q('.20'),Q('.20'),data['k'],data['axes'])
            self.assertTrue(u<=Q(data['odd_over_period_exceed'])<u+Q(1,10**6))

if __name__=="__main__":
    unittest.main()

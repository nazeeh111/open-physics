"""Independent eight-spin matrices and finite separable decompositions."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import log, tanh, sqrt
import unittest
import numpy as np

from quantum_ruler.rungs import masks, compare, support, report


def operators():
    ids=np.arange(256)
    flips=[ids^(1<<j) for j in range(8)]
    z=[1-2*((ids>>j)&1) for j in range(8)]
    return ids,flips,z


def build(odd):
    """Directly list double rungs and single-site transversals."""
    terms=[[i,i+4,j,j+4] for i,j in combinations(range(4),2)]
    for choice in product((0,1),repeat=4):
        if sum(choice)%2==odd:
            terms.append([i+4*b for i,b in enumerate(choice)])
    ids,flips,z=operators()
    h=np.zeros((256,256))
    for sites in terms:
        to=ids
        phases=1
        for i in sites:
            to=flips[i][to]
            phases=phases*z[i]
        h[to,ids]-=1
        h[ids,ids]-=phases
    return h


def thermal(spectrum,ratio):
    val,vec=spectrum
    weight=np.exp(-val*log(float(ratio))/2)
    return (vec*(weight/weight.sum()))@vec.conj().T


def transpose_leg(rho):
    return rho.reshape(16,16,16,16).transpose(0,3,2,1).reshape(256,256)


def projected(rho):
    """Probability and logical Bell fidelity of two positive leg sectors."""
    X=np.eye(16)[np.arange(16)^15]
    Z=np.diag([(-1)**i.bit_count() for i in range(16)])
    P=(np.eye(16)+X)@(np.eye(16)+Z)/4
    bell=P.reshape(-1)/2
    prob=(np.kron(P,P)*rho).sum()
    return prob,(bell@rho@bell)/prob


def exchange(i):
    z=np.arange(256)
    change=((z>>i)^(z>>(i+4)))&1
    return z^(change*((1<<i)+(1<<(i+4))))


class Swaps(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.H=[build(i) for i in (0,1)]
        cls.spectrum=[np.linalg.eigh(h) for h in cls.H]

    def test_orders(self):
        self.assertEqual(support(4),{"4":28})
        for m in (4,6,8,10,12):
            self.assertEqual(max(map(int,support(m))),2*m-4)
            for name in ("E","O"):
                self.assertEqual(len(set(masks(m,name))),1<<m)
        for args in [(3,"E"),(5,"O"),(6,"X")]:
            self.assertRaises(ValueError,masks,*args)
        self.assertRaises(ValueError,compare,4,Q(1,2))
        self.assertRaises(ValueError,compare,4,1.1)

    def test_large_exact_fraction(self):
        from decimal import Decimal
        for m,ratio in [(12,Q(501,500)),(12,Q(10019,10000)),(10,Q(10019,10000))]:
            record=compare(m,ratio)
            num,den=record["a"].split("/")
            self.assertEqual(Q(int(Decimal(num)),int(Decimal(den))),ratio**(1<<(m-1))-1)
            self.assertGreater(max(len(num),len(den),len(record["E_local_selection_probability"])),4300)
            self.assertEqual((record["E"],record["O"]),("entangled","separable") if m==12
                             else ("separable","separable"))

    def test_matrix_and_field_equivalence(self):
        ids,flips,z=operators()
        field=np.zeros((256,256),dtype=complex)
        for k in range(8):
            x,y,h=(k%4+1)*np.array([.031,-.019,.071])+np.array([-.1,.013,.001])
            field[flips[k],ids]-=x+1j*y*z[k]
            field[ids,ids]-=h*z[k]
        np.testing.assert_allclose(field,field.conj().T)
        A,B=self.H[0]+field,self.H[1]+field
        for i in range(4):
            v=exchange(i)
            np.testing.assert_allclose(A[np.ix_(v,v)],B,atol=2e-15,rtol=0)
        # Explicit unequal-time trace of spins on rungs 1, 2 and 4.
        def trace(H):
            w,U=np.linalg.eigh(H)
            b=np.exp(-w*.113)
            op=np.eye(256,dtype=complex)
            for k,t,axis in [(0,.19,"x"),(5,-.73,"y"),(3,1.1,"z")]:
                matrix=U[flips[k]] if axis=="x" else (
                    -1j*z[k][:,None]*U[flips[k]] if axis=="y" else z[k][:,None]*U)
                mat=U.conj().T@matrix
                op=op@(mat*np.exp(1j*t*(w[:,None]-w[None,:])))
            return np.dot(np.diag(op),b/b.sum())
        self.assertAlmostEqual(abs(trace(A)-trace(B)),0,places=12)

    def test_thermal_boundaries(self):
        pauli_x_all=np.eye(256)[np.arange(256)^15]
        for ratio in map(Q,("1","11/10","7/6","6/5","5/4","4/3","3/2")):
            ref=compare(4,ratio)
            states=[]
            for k,spectrum in enumerate(self.spectrum):
                rho=thermal(spectrum,ratio)
                states.append(rho)
                smallest=np.linalg.eigvalsh(transpose_leg(rho))[0]
                self.assertEqual(smallest<-1e-10,ref["EO"[k]]=="entangled")
                value=(rho*pauli_x_all).sum()
                self.assertAlmostEqual(value,0 if k else float(Q(ref["Pauli_contrast"])),places=12)
            success,f=projected(states[0])
            self.assertAlmostEqual(success,float(Q(ref["E_local_selection_probability"])),places=12)
            self.assertAlmostEqual(f,float(Q(ref["E_conditional_fidelity"])),places=12)
            for j in range(4):
                v=exchange(j)
                np.testing.assert_allclose(states[0][np.ix_(v,v)],states[1],atol=2e-13,rtol=0)

    def test_odd_decomposition(self):
        n=16
        transform=np.array([i^(15*(i.bit_count()%2)) for i in range(n)])
        idx=(np.arange(n)[:,None]*n+transform[None,:]).ravel()
        eye=np.eye(n*n)
        flip=np.eye(n)[np.arange(n)^15]
        fourier=np.array([[(-1)**(i&j).bit_count() for i in range(n)] for j in range(n)])/4
        phase=fourier@flip@fourier
        H=np.kron(fourier,fourier)
        U,V=np.kron(flip,flip),np.kron(phase,phase)
        F=eye.reshape(n,n,n,n).swapaxes(0,1).reshape(n*n,n*n)
        dz=np.diag([int(x==y) for x,y in product(range(n),repeat=2)])
        ez=np.diag([int(x==15-y) for x,y in product(range(n),repeat=2)])
        dx,ex=H@dz@H,H@ez@H
        bell=np.eye(n)[np.arange(n)^3]*np.array([(-1)**(i&6).bit_count() for i in range(n)])
        bell=bell.ravel()/4
        for ratio in (Q(7,6),Q(5,4)):
            ref=compare(4,ratio)
            t=tanh(log(float(ratio))/2)
            a=float(ratio)**8-1
            p=(1-t)*a
            central=(eye-t*U)@(eye-t*V)
            raw=central+p*(dx+dz)-p*t*(ex+ez)@F+p*p/n*F
            got=thermal(self.spectrum[1],ratio)[np.ix_(idx,idx)]
            np.testing.assert_allclose(transpose_leg(got),raw/(n+p)**2,atol=1e-13,rtol=0)
            eig=float(Q(ref["O_partial_transpose_test_eigenvalue"]))
            np.testing.assert_allclose(transpose_leg(got)@bell,eig*bell,atol=1e-13,rtol=0)
            if ref["O"]=="separable":
                h=p*t/(1-t)**2
                self.assertTrue(0<2*h<1)
                c=p*p/n
                residual=central-(1-t)**2*eye
                self.assertGreaterEqual(np.linalg.eigvalsh(residual).min(),-1e-12)
                combined=residual+p*(dx+dz)
                for A,b in [(eye,(1-t)**2-c),(eye+F,c)]:
                    self.assertGreater(b,0)
                    combined+=b*((1-2*h)*A+h*(A-ex@F)+h*(A-ez@F))
                np.testing.assert_allclose(combined,raw,atol=1e-12,rtol=0)

    def test_finite_product_averages(self):
        n=4
        eye=np.eye(n*n)
        F=eye.reshape(n,n,n,n).swapaxes(0,1).reshape(n*n,n*n)
        E=np.diag([int(i+j==n-1) for i,j in product(range(n),repeat=2)])
        phases=(1,-1,1j,-1j)
        terms=np.zeros_like(F,dtype=complex)
        other=terms.copy()
        for s,t in product(range(n),repeat=2):
            if s!=t and s+t!=n-1:
                terms[n*s+t,n*s+t]=1
        for i,j in [(0,3),(1,2)]:
            a,b=np.eye(n)[[i,j]]
            for root in phases:
                v=np.kron(a+root*b,a-root*b)
                terms+=np.outer(v,v.conj())/4
        for i,j,r,s in product([0,3],[1,2],phases,phases):
            u=sqrt(2)*(r*np.eye(n)[i]+s*np.eye(n)[j])
            v=np.kron(u,u)
            other+=np.outer(v,v.conj())/64
        np.testing.assert_allclose(terms,eye-E@F,atol=1e-14)
        np.testing.assert_allclose(other+E,eye+F-E@F,atol=1e-14)

    def test_field_radius(self):
        result=report()["examples"][2]
        self.assertTrue(Q(result["dimensionless_field_per_rung_radius"])>Q(".000031"))
        self.assertTrue(Q(result["sufficient_error_strictly_below"])>Q(".06152"))
        _,_,z=operators()
        h=Q(result["dimensionless_field_per_rung_radius"])/2
        b=log(7/6)/2
        zeeman=sum(z[k] for k in range(8))*float(h)/(2*b)
        for k,H in enumerate(self.H):
            rho=thermal(np.linalg.eigh(H+np.diag(zeeman)),Q(7,6))
            if not k:
                self.assertGreater(projected(rho)[1],.25)
            else:
                self.assertGreater(np.linalg.eigvalsh(transpose_leg(rho))[0],0)

"""Independent algebraic and numerical tests of the claims most sensitive to quantifiers."""
from pathlib import Path
from fractions import Fraction as Rat
import numpy as np
import math,sys,unittest
from scipy.special import roots_hermitenorm,ndtr
from scipy.optimize import brentq
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import choice_law as law

class ProofChecks(unittest.TestCase):
    def test_sign_obstruction(self):
        # The extremal seven-vertex comparison has exact leading-minor recurrence.
        A,B=Rat(1),Rat(2)
        for n in range(2,8):
            A,B=B,2*B-Rat(8,7)*A
            self.assertGreater(B,0)
        self.assertGreater(7/8,math.cos(math.pi/8)**2)
        nodes,w=roots_hermitenorm(70);w=w/math.sqrt(2*math.pi)
        H=[np.ones_like(nodes),nodes.copy()]
        for j in range(2,44):
            H.append((nodes*H[-1]-math.sqrt(j-1)*H[-2])/math.sqrt(j))
        rng=np.random.default_rng(85076)
        for _ in range(100):
            m=rng.integers(1,13)
            ids=np.sort(rng.choice(np.arange(7,44,2),m,replace=False))
            c=rng.normal(size=m);z=c@np.array(H)[ids]
            y=(w*(nodes**2-1))@(z*z)
            u=np.sqrt(ids)*c
            rhs=2*(u@u)+2*np.sum(np.sqrt(1+1/ids[:-1])*u[1:]*u[:-1]*(np.diff(ids)==2))
            self.assertAlmostEqual(y,rhs,delta=1.e-9)
            self.assertGreaterEqual(rhs+1.e-10,2*(1-math.sqrt(8/7)*math.cos(math.pi/(m+1)))*(u@u))

    def test_exact_support(self):
        # Fraction-free tridiagonal determinant and a rational Schur-complement witness.
        n=12;d=[2*(7+2*i) for i in range(n)]
        v=[1,d[0]]
        for j in range(9,30,2):v.append(2*j*v[-1]-j*(j-1)*v[-2])
        self.assertTrue(all(t>0 for t in v[:-1]))
        self.assertEqual(v[-2:],[3837639401280,-302790704197760])
        # Work in unnormalized probabilists' Hermites to keep all entries rational.
        f=[math.factorial(7+2*i) for i in range(n)]
        z=[Rat(i*j) for i,j in zip(d,f)]
        for i in range(1,n):z[i]-=f[i]**2/z[i-1]
        w=[Rat(0)]*(n-1)+[Rat(1)]
        for i in reversed(range(n-1)):w[i]=-f[i+1]*w[i+1]/z[i]
        self.assertTrue(all(w))
        Q=sum(i*j*x*x for i,j,x in zip(d,f,w))+2*sum(f[i]*w[i-1]*w[i] for i in range(1,n))
        self.assertEqual(Q/f[-1],Rat(v[-1],v[-2]))
        self.assertLess(Q,0)
    def test_trace_bound(self):
        # Gaussian L2 restriction on the transverse variables of a degree-six tensor series.
        rng=np.random.default_rng(932)
        A=np.zeros(7)
        for j in range(0,7,2):
            A[j]=(-1)**(j//2)*math.sqrt(math.factorial(j))/(2**(j//2)*math.factorial(j//2))
        B=np.outer(A,A)
        for _ in range(80):
            x=rng.normal(size=(7,7,7))
            x[np.indices((7,7,7)).sum(axis=0)>6]=0.
            y=np.einsum('ijk,jk->i',x,B)
            self.assertLessEqual(y@y,(x*x).sum()*(B*B).sum())
    def test_frame_derivative(self):
        rng=np.random.default_rng(84656)
        for j in range(110):
            theta,v,w=[rng.standard_normal(10) for _ in range(3)]
            theta/=np.linalg.norm(theta);r=np.linalg.norm(w)
            def frame(x):
                n=x/np.linalg.norm(x);m=n@theta
                return n,(theta-m*n)/math.sqrt(1.-m*m)
            n,e=frame(w);m=n@theta
            D=(v-n*(v@n))/r
            E=-(D@e)*n-m/math.sqrt(1.-m*m)*(D-e*(e@D))
            dx=1.e-5
            a,b=[(x-y)/(2*dx) for x,y in zip(frame(w+dx*v),frame(w-dx*v))]
            np.testing.assert_allclose(D,a,atol=1.e-8)
            np.testing.assert_allclose(E,b,atol=1.e-8)
        # Kernel K(w)=s^7. This explicit term divided by the old bound
        # grows like 1/t near the stop with E=t^6.
        for t in [.05,.005,.0005]:
            # Divide the exact centered difference analytically before evaluation.
            E=t**6
            z=7*(1.-t*t)*(6*t**5+20*t**3*E**2*(1-t*t)+6*t*E**4*(1-t*t)**2)
            self.assertGreater(z/E,40/t)
            self.assertLess(z/t**5,43.)

    def test_blind_allocation_enlargement(self):
        count=0
        for k in [2,3,5]:
            den=(k+1)**(k+1)
            for N in range(1,29):
                for l in range(1,N+1):
                    t=k**k*(N+2*l)**(k+1)
                    for i in range(N+1):
                        x=max(l,((i+l-1)//l)*l)
                        for j in range(N-i+1):
                            y=max(l,((j+l-1)//l)*l)
                            q=den*(x**k+y**k)
                            b=(t+q-1)//q
                            self.assertGreaterEqual(b,N-i-j)
                            self.assertTrue(t<=b*q<t+q)
                            count+=1
        self.assertGreater(count,200000)
    def test_information_units(self):
        for k in (2,3,5):
            f=law.specification(k);lam=.9
            for a,b in [(28,7),(300,100)]:
                I=f['leading']**2*b*(a/8192)**k
                q=law.info([a],b,8192,f,lam)
                self.assertAlmostEqual(q['I'],I*lam**2,places=14)
                self.assertAlmostEqual(q['asymptotic'],ndtr(.5*lam*math.sqrt(I)),places=14)
    def test_inversion(self):
        # A nonmonotone cubic, with both possible signs. The tail
        # becomes monotone above the two finite extrema.
        x=np.array([2.15,2.4,2.6,2.9])
        t=np.array([.33,3.,0.,-1.])
        p=np.polynomial.Polynomial([t[0],-t[1],0.,-t[3]])
        y=p(x)
        self.assertGreater(min(y),p(-1.))
        for a,v in zip(x,y):
            roots=(p-v).roots()
            r=[z.real for z in roots if abs(z.imag)<1.e-10]
            self.assertEqual(len(r),1)
            self.assertAlmostEqual(ndtr(r[0]),ndtr(a),places=13)
        coef=np.linalg.solve(np.vander(x,4,increasing=True),y)
        np.testing.assert_allclose(coef,p.coef,atol=1.e-10)
if __name__=='__main__':unittest.main()

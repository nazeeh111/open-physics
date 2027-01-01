"""Independent microscopic and covariance checks for the shared activation."""
import math
import subprocess
import unittest
import sys
from pathlib import Path
import numpy as np
from scipy.linalg import solve_sylvester
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import angular
from varlaw import Field,shape,band,gauss,raw

class VarianceChecks(unittest.TestCase):
    def test_orthogonal_projection(self):
        d=8;spec=shape();r=.92
        theta=np.array([.33,.87,0.,-.4])
        P,p=gauss(112)
        for delta in (-.95,0.,.95):
            f=Field(d,spec,delta)
            v=angular.conditional(P,theta[:,None],delta)
            values=angular.moments(d,spec,r,P,p,v)
            expected=np.array([f(0,[r,m]) for m in theta])
            np.testing.assert_allclose(expected[:,0],values[0],atol=5.e-10)
            np.testing.assert_allclose(expected[:,1],np.sqrt(1.-theta*theta)*values[1]/r,atol=5.e-10)
            if delta==0.:
                np.testing.assert_allclose(values[2],values[3],atol=2.e-12)
                np.testing.assert_allclose(values[4],0.,atol=2.e-12)

    def test_covariance(self):
        # Work directly in all coordinates, conditioning on the independent teacher Z.
        # Use piecewise Gaussian quadrature across the variance discontinuity.
        from scipy.special import roots_legendre
        d=4;m=.42;r=.88;delta=-.95;sp=shape();n=42
        u,p=roots_legendre(n)
        z=[];pr=[]
        for a,b in [(-10.,-band),(-band,band),(band,10.)]:
            t=a+(b-a)*.5*(u+1.)
            z.extend(t);pr.extend(p*(b-a)*.5*np.exp(-t*t/2)/math.sqrt(2*math.pi))
        # Perpendicular coordinates use a rule exact through fourth moments.
        yp,pp=gauss(100);y,py=gauss(3)
        Z,P,Q,Q2=[t.ravel() for t in np.meshgrid(z,yp,y,y,indexing='ij')]
        wt=np.einsum('i,j,k,l->ijkl',pr,pp,py,py).ravel()
        V=1.+delta*np.sign(np.abs(Z)-band)
        h=math.sqrt(1.-m*m)
        X=np.stack([m*Z+h*P,h*Z-m*P,Q,Q2],axis=1)
        g,l,b=[a*sp['c'] for a in raw(X[:,0]*r,sp['b'])]
        phi=np.column_stack([np.ones(len(Z)),g,l[:,None]*X])
        grad=np.column_stack([np.zeros(len(Z)),l,b[:,None]*X])
        H=(phi.T*wt)@phi
        J=(phi.T*(wt*V))@phi
        C=solve_sylvester(H,H,J)
        y=[]
        for v in range(3):
            q=grad*X[:,v,None];D=(phi.T*wt)@q
            A=solve_sylvester(H,H,D+D.T)
            y.append(q-phi@A.T)
        def B(i,j):return (wt*V)@np.sum((y[i]@C)*y[j],axis=1)
        t,p=gauss(120)
        v=angular.conditional(t,np.array([[m]]),delta)
        est=angular.moments(d,sp,r,t,p,v)
        np.testing.assert_allclose([B(1,1),B(2,2),B(1,0)],est[2:,0],rtol=2.e-9,atol=2.e-10)

    def test_gradients(self):
        sp=shape();d=5;eta=.002
        rng=np.random.default_rng(921784)
        q=rng.normal(size=2*d+2);x=rng.normal(size=d)
        args=[-2,sp['a'],sp['b'],sp['w'],sp['c'],d,-1.,eta,*q,*x]
        binary=Path('work/variance')
        if not binary.is_file():
            self.skipTest('Build work/variance to exercise the simultaneous C++ update')
        out=subprocess.check_output([str(binary)],input=' '.join(map(str,args))+'\n',text=True)
        actual=np.fromstring(out,sep=' ')
        def f(z):
            t=math.sqrt(2.)*(z[2:].reshape(2,-1)@x)
            y=z[:2]@(1.+sp['c']*raw(t,sp['b'])[0])/math.sqrt(2.)
            return (y+1.)**2/2
        h=1.e-5
        expected=q-eta*np.array([(f(q+h*u)-f(q-h*u))/(2*h) for u in np.eye(len(q))])
        np.testing.assert_allclose(expected,actual,rtol=2.e-10,atol=1.e-11)

    def test_solver(self):
        sp=shape()
        for a in (0.,-.95):
            q=angular.solve(12,sp,a,.003,.25,[.1,.2,.3,.4,.5],[.1,.2,.35],nx=128,hmax=.01,nq=96,nr=8)
            self.assertAlmostEqual(q['hit'][1][0],0.,places=10)
            self.assertTrue(np.min(np.diff(q['hit'],axis=0))>-1.e-11)
            self.assertTrue(np.max(np.diff(q['hit'],axis=1))<1.e-11)
            self.assertTrue(np.all(np.asarray(q['path'])[:,1]**2<=np.asarray(q['path'])[:,2]))

if __name__=='__main__':unittest.main()

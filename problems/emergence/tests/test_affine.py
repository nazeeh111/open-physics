"""Checks that avoid training or validation data from the forecast."""
import unittest,sys,subprocess,math
from pathlib import Path
import numpy as np
from scipy.special import roots_hermitenorm,eval_hermitenorm
from scipy.linalg import solve_sylvester
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import affinelaw as law

class AffineTests(unittest.TestCase):
    def test_channels(self):
        z,m=roots_hermitenorm(3200);m=m/np.sqrt(2*np.pi)
        for args in [(1.,14.,7,False),(.25,10.,9,False),(.15,8.,7,True)]:
            f=law.signal(*args);y=law.target(z,f)-1.
            self.assertAlmostEqual(m@(y*y),1.,places=11)
            self.assertAlmostEqual(m@((z*z-1.)*y*y),f['Q'],places=11)
            n=f['rank']
            for j in range(n+1):
                v=m@(eval_hermitenorm(j,z)*y)/np.sqrt(math.factorial(j))
                self.assertAlmostEqual(v,0. if j<n else f['leading'],delta=2.e-13)
            if not Path('work/affine').is_file():continue
            zz=np.array([0.,.12,-.17,.33,-1.337,2.57,-4.2])
            lines=[' '.join(map(str,[-1,f['a'],f['w'],f['sd'],int(f['outer']),len(f['polynomial']),*f['polynomial'],x])) for x in zz]
            out=subprocess.check_output(['work/affine'],text=True,input='\n'.join(lines)+'\n')
            np.testing.assert_allclose(law.target(zz,f),np.fromstring(out,sep=' '),atol=3.e-15)
    def test_rotation(self):
        if not Path('work/affine').is_file():self.skipTest('build work/affine')
        d=13;rng=np.random.default_rng(21476)
        V=rng.normal(size=(2,d+1))*.2
        x=rng.normal(size=d);y=1.5;eta=.015
        T=np.array([[1.,1.],[1.,-1.]])/np.sqrt(2.)
        z=T@V
        args=[-2,d,eta,y,*z[:,0],*z[:,1:].ravel(),*x]
        out=subprocess.check_output(['work/affine'],text=True,input=' '.join(map(str,args))+'\n')
        actual=np.fromstring(out,sep=' ')
        p=V[:,1:]@x+1./np.sqrt(2)
        g=eta*(y-V[:,0]@p)
        V[:,1:]+=g*V[:,0,None]*x
        V[:,0]+=g*p
        u=T@V
        np.testing.assert_allclose(np.r_[u[:,0],u[:,1:].ravel()],actual,atol=5.e-16)
    def test_lyapunov(self):
        for H in (.125,.25,.425):
            for Q in (-.8,-.5,.875):
                for m in (-.78,-.15,0.,.3,.9):
                    for R in (0.,.02,.25,1.):
                        u=law.coeff(H,Q,R)
                        a=u['a'];v=u['S']
                        B=np.array([[R,a,0],[a*(R-H),a*a,0],[a*R*m,0,a*a]])
                        s=np.sqrt(1.-m*m)
                        P=np.array([[1.,0.],[a,0.],[a*m,a*s]])
                        M=v*np.eye(2)+Q*np.outer([m,s],[m,s])
                        J=P@M@P.T;C=solve_sylvester(B,B.T,J)
                        self.assertGreater(np.linalg.eigvals(B).real.min(),0.)
                        self.assertAlmostEqual(C[0,0],(v+Q*m*m)/(2*(R+a*a)),places=10)
                        self.assertAlmostEqual(-a*(C[0,2]-m*C[0,1])-H*m*C[0,0],m*(u['g']-u['b']*m*m),places=10)
                        self.assertAlmostEqual(-R*C[0,0]-a*C[0,1]+H*C[0,0],-.5*(v+Q*m*m)*(1-H/(R+a*a)),places=10)
    def test_clock(self):
        z,m=roots_hermitenorm(256);m=m/np.sqrt(2*np.pi)
        for H in (.125,.25):
            u=law.transient(H,-.8,.5)
            q=law.clock(u,96,[.15,.35,.6],[40.,80.,120.,160.],z/np.sqrt(96))
            for v in q:
                self.assertTrue(np.all(np.diff(v['pop'])>=0.))
                np.testing.assert_allclose(m@np.asarray(v['conditional']),v['pop'],atol=1.e-7)
if __name__=='__main__':unittest.main()

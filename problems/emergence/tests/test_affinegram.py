"""Check the compressed update on arbitrary projected examples and the noise corrector."""
import math,sys,subprocess,unittest
from pathlib import Path
import numpy as np
from scipy.linalg import solve_sylvester
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from affinefilter import projected,corrected
from affinelaw import coeff,signal,transient,target
from scipy.special import roots_hermitenorm,eval_hermitenorm

def state(a,b,u,w):
    r=np.linalg.norm(w)
    return np.array([a,u@u,b/r,u@w/r,u[0],w[0]/r,r*r])

class ExactGram(unittest.TestCase):
    def test_old_gradients(self):
        if not Path('work/affinegram').exists():self.skipTest('compile work/affinegram')
        rng=np.random.default_rng(7341)
        old=[];expect=[]
        for i in range(256):
            d=6+i%67
            u,w=rng.standard_normal((2,d))/math.sqrt(d)
            w*=10**(-8*(i%7)/6)
            r=np.linalg.norm(w);a,b=.7,r*.08
            X=rng.standard_normal(d);eta=.4/d;Y=float(rng.normal())
            n=w/r;t=np.eye(1,d)[0]
            e=n-n[0]*t;e/=np.linalg.norm(e)
            f=u-u[0]*t-(u@e)*e;f/=np.linalg.norm(f)
            vals=[X[0],X@e,X@f]
            rest=X@X-np.dot(vals,vals)
            args=[-1,*state(a,b,u,w),*vals,rest,eta,Y]
            old.append(' '.join(map(str,args)))
            h=eta*(Y-a*(1.+u@X)-b*(w@X))
            expect.append([n@X,u@X,0.,*state(a+h*(1+u@X),b+h*(w@X),u+h*a*X,w+h*b*X)])
        z=subprocess.check_output(['work/affinegram'],text=True,input='\n'.join(old)+'\n')
        np.testing.assert_allclose(np.array([np.fromstring(s,sep=' ') for s in z.splitlines()]),expect,atol=5.e-14,rtol=5.e-14)
    def test_noise(self):
        for H in (.125,.25,.275,.4):
            for Q in (-.8,-.6,.2):
                for R in (0.,.01,.32,2.3):
                    z=coeff(H,Q,R)
                    a=z['a'];S=z['S']
                    D=np.array([[R,a,0],[a*(R-H),a*a,0],[0,0,a*a]])
                    P=np.array([[1.,0.],[a,0.],[0.,a]])
                    N=np.diag([S,S+Q])
                    L=np.zeros((3,3));L[0,2]=L[2,0]=-a
                    # Psi=(1/2) y.T @ phi @ y
                    phi=solve_sylvester(D.T,D,L)
                    C=solve_sylvester(D,D.T,P@N@P.T)
                    M=phi@P
                    M[0,1]+=1.
                    self.assertAlmostEqual(z['c']*np.trace(C@M@N@M.T),projected(H,Q,R),places=11)
        for H in (.125,.25,.275):
            u=corrected(H,-.73,.5);v=transient(H,-.73,.5)
            self.assertTrue(v['added']*.5<u['added']<v['added'])
    def test_targets(self):
        g,p=roots_hermitenorm(1600);p/=math.sqrt(2*math.pi)
        for a,w,k in [(.5,9.,7),(.75,10.,9),(.4,8.,5)]:
            f=signal(a,w,k);y=target(g,f)-1.
            self.assertAlmostEqual(p@(y*y),1.,places=11)
            self.assertAlmostEqual(p@((g*g-1)*y*y),f['Q'],places=11)
            self.assertGreater(abs(f['leading']),1.e-9)
            for j in range(k+1):
                c=p@(y*eval_hermitenorm(j,g))/math.sqrt(math.factorial(j))
                self.assertAlmostEqual(c,0. if j!=k else f['leading'],delta=1.e-12)
if __name__=='__main__':unittest.main()

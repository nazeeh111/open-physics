"""Independent checks for the design and sampling kernels of the source-choice study."""
from pathlib import Path
import sys,subprocess,unittest,math
import numpy as np
from scipy.integrate import quad
from scipy.special import eval_hermitenorm,ndtr
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import choice_law as law
from choice_public import statistics,choose
import choice

class ChoiceTest(unittest.TestCase):
    def test_ranks(self):
        for k in (2,3,5):
            f=law.specification(k)
            px=lambda x:math.exp(-.5*x*x)/math.sqrt(2.*math.pi)
            sides=[-np.inf]+f['cuts']+[np.inf]
            for j in range(k+1):
                def fun(x):return law.response(x,f)*eval_hermitenorm(j,x)*px(x)/math.sqrt(math.factorial(j))
                m=sum(quad(fun,a,b,epsabs=2.e-13)[0] for a,b in zip(sides,sides[1:]))
                self.assertAlmostEqual(m,f['leading'] if j==k else 0.,places=11)
            for r in [.03,.55,.97]:
                # Direct conditional integral instead of differentiating a Gaussian rectangle.
                def g(x):
                    z=(np.asarray(sides)-r*x)/math.sqrt(1.-r*r)
                    s=(-1.)**np.arange(k,-1,-1)
                    return float(np.diff(ndtr(z))@s)*law.response(x,f)*px(x)
                h=sum(quad(g,a,b,epsabs=1.e-11)[0] for a,b in zip(sides,sides[1:]))
                self.assertAlmostEqual(h,law.kernel(r,f),places=10)
                self.assertAlmostEqual(h,law.curve(r,k),places=9)
                self.assertAlmostEqual(law.curve(-r,k),(-1)**k*h,places=9)

    def test_public(self):
        rng=np.random.default_rng(62567);Q=rng.normal(size=13);Q/=np.linalg.norm(Q)
        X=rng.normal(size=(9,13));z=X@Q
        v,R=choice.source_summary(X,z)
        self.assertAlmostEqual((v@Q)**2,R,places=13)
        f=law.specification(3);y=np.array([1,-1,1]);U=rng.normal(size=(3,3))
        r=np.array([.2,.1,.17]);g=law.regression(U,r[:,None],f)
        cond=np.prod(.5*(1+.9*g*y),axis=1)
        z=statistics(f,.9,r,U,y)
        pic,prob,conf=choose(z)
        expected=np.array([cond[0]/(cond[0]+.125),cond[1]/(cond[1]+cond[2])])
        np.testing.assert_allclose(prob,expected,atol=1.e-14)
        np.testing.assert_array_equal(pic,(prob<.5).astype(int))
        alt=z.copy();alt[1:]=[9.,-4.]
        self.assertEqual(choose(alt)[1][0],prob[0])
        alt=z.copy();alt[0]=12.
        self.assertEqual(choose(alt)[1][1],prob[1])

    def test_updates(self):
        if not Path('work/choice').exists():self.skipTest('build work/choice')
        rng=np.random.default_rng(5778);args=[];out=[]
        for k in [2,3,5]:
            f=law.specification(k)
            for x in [*f['cuts'],-2.,-.01,.13,1.,2.2]:
                args.append([-2,k,*f['cuts'],x]);out.append([law.response(x,f)])
        for mode in [0,1]:
            for j in range(54):
                d=j+4;w=rng.normal(size=d);w/=np.linalg.norm(w)
                x=rng.normal(size=d);y=rng.normal();scale=.65/d
                args.append([-1,d,mode,y,scale,*w,*x])
                p=w@x
                if mode:
                    g=np.tanh(p)
                    w+=scale*(np.tanh(y)-g)*(1.-g*g)*x;w/=np.linalg.norm(w)
                else:w+=scale*(y-p)*x
                out.append(w)
        rows=subprocess.check_output(['work/choice'],text=True,input='\n'.join(' '.join(map(str,a)) for a in args)+'\n').splitlines()
        self.assertEqual(len(rows),len(out))
        for y,v in zip(rows,out):np.testing.assert_allclose(np.fromstring(y,sep=' '),v,atol=2.e-13)

    def test_tanh(self):
        from scipy.special import roots_hermitenorm
        x,w=roots_hermitenorm(122);w/=np.sqrt(2.*np.pi)
        b=law.nonlin_field(.65,96,1001)
        for m in [0.,.33,.67,.9,.985]:
            Z=m*x[None,:]+np.sqrt(1.-m*m)*x[:,None]
            S=np.tanh(x)[None,:]
            L=(np.tanh(Z)-S)*(1-S*S)
            v=.65*w@(L*(Z-m*x[None,:])-.65*m*.5*L*L)@w
            self.assertAlmostEqual(v,b(m),delta=1.1e-6)
        t=np.linspace(.001,7.,51)
        np.testing.assert_allclose(law.linear(t)**2,1-np.exp(-t),atol=1.e-13)
if __name__=='__main__':unittest.main()

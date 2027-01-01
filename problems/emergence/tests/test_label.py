"""Independent checks for Gaussian risk, the projected simultaneous step and stable sorting."""
import math,subprocess,unittest,sys
from pathlib import Path
import numpy as np
from scipy.special import roots_hermitenorm,eval_hermitenorm
from scipy.integrate import quad
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import labelclock as c
import labelmoments as q
cases=[(5,.65,1.24),(5,1.6,1.28),(7,1.6,1.35)]
def header(f):return [f['a'],len(f['c']),*f['c']]
class LabelTests(unittest.TestCase):
    def test_kernel(self):
        z,p=roots_hermitenorm(384);p=p/math.sqrt(2.*np.pi)
        for k,a,cut in cases:
            f=c.signal(k,a);g=c.link(z,f)[0]
            self.assertAlmostEqual(p@(g*g),1.,places=11)
            for j in range(k+1):
                u=p@(g*eval_hermitenorm(j,z))/math.sqrt(math.factorial(j))
                if j<k:self.assertLess(abs(u),2.e-11)
                else:self.assertGreater(abs(u),1.e-5)
            for m in (-1.,-.72,0.,.48,.90,1.):
                prod=m*z[:,None]+math.sqrt(1.-m*m)*z[None,:]
                b=c.link(prod,f)[0]
                expected=(g*p)@b@p
                self.assertAlmostEqual(float(q.correlation(f,m)),expected,places=10)
                actual=p@((g[:,None]-.32*prod-.85*b)**2)@p
                self.assertAlmostEqual(actual,q.skill(f,np.asarray(m),.32,.85),places=10)
    def test_group_gradient(self):
        z,p=roots_hermitenorm(384);p/=math.sqrt(2*math.pi)
        for k,a,cut in cases:
            f=c.signal(k,a);table=q.tilted(f,cut,nz=26,nm=41)
            # An independent, direct two-dimensional quadrature at non-grid states.
            x,h=q.quad(f,cut,36);X=x[:,None];y=c.link(X,f)[0];high=abs(y)>cut
            for m in (-.35,.80):
                s=m*X+math.sqrt(1.-m*m)*z[None,:];g,dg=c.link(s,f)
                A=.67;B=-.32;rate=.045;scale=.7
                e=y-A*s-B*g
                D=e*(A+B*dg)
                for b in range(3):
                    w=(h[:,None]*p[None,:])*(high if b==1 else (~high if b==0 else 1.))
                    w=w/w.sum()
                    direct=np.array([np.sum(w*(D*(X-m*s)-.5*rate*m*D*D)),np.sum(w*e*s),np.sum(w*e*g)*scale**2])
                    got=c.vel([m,A,B],scale,table['interp'](m)[b],rate)
                    np.testing.assert_allclose(direct,got,rtol=3.e-8,atol=7.e-10)
    def test_gradient_and_permutation(self):
        if not Path('work/label').exists():self.skipTest('build work/label')
        rng=np.random.default_rng(45245);lines=[];expect=[]
        for k,a,cut in cases:
            f=c.signal(k,a)
            for s in np.linspace(-4.,4.,13):
                lines.append(' '.join(map(str,[-1,*header(f),s])))
                expect.append(c.link(s,f))
            for j in range(24):
                d=31;eta=.007;scale=.7
                X=rng.normal(size=d);y=rng.normal()
                w=rng.normal(size=d);w/=np.linalg.norm(w);u,v=rng.normal(size=2)
                z=w@X;g,dg=c.link(z,f)
                inc=eta*(y-u*z-v*scale*g)
                new=w+inc*(u+v*scale*dg)*X;new/=np.linalg.norm(new)
                lines.append(' '.join(map(str,[-2,*header(f),d,y,eta,scale,u,v,*w,*X])))
                expect.append(np.r_[u+inc*z,v+inc*scale*g,new])
            n=75;t=44
            y=rng.normal(size=n)
            lines.append(' '.join(map(str,[-3,*header(f),n,t,cut,*y])))
            for u in (1,-1):
                q1=np.argsort(u*(abs(y[:t])>cut),kind='stable')
                expect.append(np.r_[q1,np.arange(t,n)])
            expect.append(np.arange(n))
        out=subprocess.check_output(['work/label'],text=True,input='\n'.join(lines)+'\n').splitlines()
        self.assertEqual(len(out),len(expect))
        for a,b in zip(out,expect):np.testing.assert_allclose(np.fromstring(a,sep=' '),b,atol=4.e-12,rtol=1.e-11)
if __name__=='__main__':unittest.main()

"""Pair interventions, digital label codes, microscopic order response and sensor."""
import math,sys,unittest,subprocess
from pathlib import Path
import numpy as np
from scipy.special import ndtr
from scipy.integrate import quad
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import orderlaw as o

class OrderLawTests(unittest.TestCase):
    def test_moments(self):
        # Exact integer identities before the common affine change of label magnitude.
        for j in range(2,10):
            w='AB'
            for h in range(1,j):w=w+''.join('B' if c=='A' else 'A' for c in w)
            self.assertEqual(w[:4],'ABBA')
            self.assertTrue(all((c=='B')==(i.bit_count()%2) for i,c in enumerate(w)))
            s=lambda h:sum((1 if c=='B' else -1)*i**h for i,c in enumerate(w))
            self.assertTrue(all(s(h)==0 for h in range(j)))
            self.assertNotEqual(s(j),0)
        z=o.values(o.codebook())
        self.assertAlmostEqual(np.mean(z**2),1.,places=14)
        for j in range(6):
            self.assertAlmostEqual(np.mean([(-1)**i.bit_count()*v**j for i,v in enumerate(z)]),0.,places=14)
    def test_labels(self):
        if not Path('work/reorder').is_file():self.skipTest('build work/reorder')
        c=o.codebook();cmd=[];expected=[]
        for i,m in enumerate(o.values(c)):
            for s in (-1,1):
                cmd.append(f"-1 {c['count']} {c['scale']} {c['span']} {1.+s*m}")
                expected.append([i.bit_count()&1,s])
        r=subprocess.check_output(['work/reorder'],input='\n'.join(cmd)+'\n',text=True)
        np.testing.assert_array_equal(np.array([np.fromstring(s,sep=' ') for s in r.splitlines()]),expected)
    def test_pair(self):
        if not Path('work/reorder').is_file():self.skipTest('build work/reorder')
        c=o.codebook();rng=np.random.default_rng(8147)
        lines=[];expects=[];d=11;eta=.02
        for j in range(120):
            init=.2*rng.normal(size=2+2*d)
            X=rng.standard_normal((2,d))
            i=rng.integers(0,len(o.values(c)),2);eps=rng.choice([-1,1],size=2);Y=1.+eps*o.values(c)[i]
            bit=np.array([int(v).bit_count()%2 for v in i])
            wt=init[d+2:];P=X@wt/np.linalg.norm(wt)
            h=eps.prod()*np.sign(P).prod()*(bit[1]-bit[0])
            for choice in (1,0,-1):
                args=[-2,c['count'],c['scale'],c['span'],d,choice,eta,*init,*X[0],Y[0],*X[1],Y[1]]
                lines.append(' '.join(map(str,args)))
                z=init.copy()
                for k in ([1,0] if choice*h<0 else [0,1]):
                    a,b=z[:2];u=z[2:d+2];w=z[d+2:];x=X[k]
                    du=1.+u@x;dw=w@x
                    z+=eta*(Y[k]-a*du-b*dw)*np.r_[du,dw,a*x,b*x]
                a,b=z[:2];u=z[2:d+2];w=z[d+2:];p=a*u+b*w
                expects.append([h,0.,w[0]/np.linalg.norm(w),w@w,u@u,a,1.+(a-1.)**2+p@p,p[0]/np.linalg.norm(p),bit@(P**2-1),float(choice*h<0),*z])
        r=subprocess.check_output(['work/reorder'],input='\n'.join(lines)+'\n',text=True)
        np.testing.assert_allclose(np.array([np.fromstring(s,sep=' ') for s in r.splitlines()]),expects,atol=5.e-14,rtol=5.e-14)
    def test_velocity(self):
        c=o.codebook();p=o.constant(.17,.5,c)
        phi=lambda x:math.exp(-x*x/2)/math.sqrt(2*math.pi)
        for m in (-.75,-.1,.2,.54,.9):
            s=math.sqrt(1-m*m)
            def integrand(z):
                # E[(Z-mP)sign(P) | Z] and E[P^2-1 | Z], P=m Z+s E
                return (s*s*z*(2*ndtr(m*z/s)-1.)-2*m*s*phi(m*z/s))*phi(z)
            calc=2.*quad(integrand,1.,12.)[0]
            vel=.5*math.sqrt(2./math.pi)*calc/c['scale']**2
            self.assertAlmostEqual(vel,o.drift(m,p)-m*p['g'],places=11)
            est=quad(lambda z:((m*z)**2+s*s-1.)*phi(z),1.,12.)[0]/o.phi
            self.assertAlmostEqual(est,m*m,places=11)
        self.assertAlmostEqual(o.drift(math.sqrt(p['limit']),p),0.,places=11)
        for z in (.1,.35,.55):
            h=1.e-5
            value=(o.primitive(z+h,p)-o.primitive(z-h,p))/(2*h)
            self.assertAlmostEqual(value,p['growth']/o.drift(z,p),places=6)
if __name__=='__main__':unittest.main()

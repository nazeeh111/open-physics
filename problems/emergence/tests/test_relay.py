"""Sector conditioning, ordered projections and independent Gaussian-integration checks."""
from pathlib import Path
import sys,math,unittest,subprocess
import numpy as np
from scipy.special import roots_hermitenorm,roots_laguerre
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import relaylaw as law
class RelayTests(unittest.TestCase):
    def test_alphabet(self):
        z=law.alphabet()
        for k in range(4):
            h=[j for j in range(64) if law.decode(j)==k]
            self.assertEqual(len(h),16)
            np.testing.assert_allclose([np.mean(z[h]),np.mean(z[h]**2)],[1./law.label_spec()['scale'],1.],atol=3.e-15)
    def test_velocity(self):
        p=law.constants()
        r,pr=roots_laguerre(9);u,pu=roots_hermitenorm(10);pu/=math.sqrt(2*math.pi)
        theta=(np.arange(32)+.37)*math.pi/16
        a,g,h=[z.ravel() for z in np.meshgrid(np.sqrt(2*r),theta,u,indexing='ij')]
        P=np.stack([a*np.cos(g),a*np.sin(g)],axis=1)
        wt=np.einsum('i,j,k->ijk',pr,np.ones(32)/32,pu).ravel()
        vals=law.alphabet()
        for m in np.array([[0.,0.],[.64,-.75],[.05,.17],[-.68,-.08]]):
            S=P@m+np.sqrt(1.-m@m)*h
            for b in (0.,.79,1.57,1.97):
                # Given the decoded class, the hidden polar coordinates remain Gaussian.
                # The original sector probabilities set the residual sign probabilities.
                vel=np.zeros(2);J=np.zeros((2,2))
                for sign in (-1,1):
                    q=np.cos(g-b)**2
                    if sign<0:q=1.-q
                    group=0 if sign>0 else 1
                    y=np.array([1.5+sign*x for i,x in enumerate(vals) if law.decode(i)==group])
                    A=S*(y.mean()-.5*S*S)
                    B=S*S*(np.mean(y*y)-S*S*y.mean()+.25*S**4)
                    vel+=(wt*q*A)@(P-S[:,None]*m)-.5*p['c']*m*np.sum(wt*q*B)
                    J+=(P.T*(wt*q*B))@P
                np.testing.assert_allclose(vel,law.field(m,b,p),atol=1.e-12)
                if np.max(abs(m))==0.:np.testing.assert_allclose(J,2.5*np.eye(2),atol=1.e-12)
    def test_relay_products(self):
        for b in (.034,.21,.63):
            v=[np.array([np.cos(t),np.sin(t)]) for t in [0.,b,math.pi/2.,b+math.pi/2.]]
            def level(ids):
                m=np.eye(2)
                for i in ids:m=np.outer(v[i],v[i])@m
                return np.linalg.norm(m)
            self.assertAlmostEqual(level([0,1,2,3]),law.gain(b),places=12)
            self.assertAlmostEqual(level([0,2,1,3]),0.,places=12)
    def test_raw(self):
        if not Path('work/relay').is_file():self.skipTest('build work/relay')
        h=law.label_spec();args=[];exp=[]
        for i,x in enumerate(law.alphabet()):
            for e in (-1,1):
                args.append([-1,h['span'],h['scale'],1.5+e*x]);exp.append([law.decode(i)^(e<0)])
        rng=np.random.default_rng(35783)
        for i in range(180):
            d=5+i%40;n=rng.normal(size=d);n/=np.linalg.norm(n)
            x=rng.normal(size=d);y=1.5+rng.normal();s=n@x;eta=.19/d
            v=n+eta*(y-.5*s*s)*s*x;v/=np.linalg.norm(v)
            u=n[2:]@x[2:]/np.linalg.norm(n[2:])
            z=x[2:]@x[2:]-u*u
            args.append([-2,h['span'],h['scale'],*n[:2],*x[:2],u,z,y,eta]);exp.append(np.tile(v[:2],2))
            args.append([-3,h['span'],h['scale'],d,y,eta,*n,*x]);exp.append(v)
        f=subprocess.check_output(['work/relay'],text=True,input='\n'.join(' '.join(map(str,x)) for x in args)+'\n')
        self.assertEqual(len(f.splitlines()),len(exp))
        for line,t in zip(f.splitlines(),exp):
            np.testing.assert_allclose(np.fromstring(line,sep=' '),t,atol=2.e-13)
if __name__=='__main__':unittest.main()

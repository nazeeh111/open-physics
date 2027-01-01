"""Independent heat-bath distribution checks and a full direct matrix covariance calculation."""
from pathlib import Path
import sys,math,subprocess,unittest
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import ndtr
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import spinlaw as s

def run(args):
    table='\n'.join(' '.join(map(str,x)) for x in args)+'\n'
    q=subprocess.check_output(['work/spin'],input=table,text=True)
    return np.stack([np.fromstring(r,sep=' ') for r in q.splitlines()])

class SpinTests(unittest.TestCase):
    def test_clock(self):
        for x in [-5.5,-.77,-.04,0.,.02,.10,1.,5.5]:
            z=quad(lambda q:math.exp(q*x),-1.,1.)[0]
            y=quad(lambda q:math.exp(q*x)*q,-1.,1.)[0]
            self.assertAlmostEqual(s.langevin(x),y/z,places=12)
        for m in [.01,.22,.35,.50]:
            r=1.e-5
            self.assertAlmostEqual(math.log(s.coordinate(m)/s.coordinate(r)),quad(lambda x:1/s.field(x),r,m,epsabs=1.e-11)[0],places=8)

    def test_inverse(self):
        if not Path('work/spin').is_file():self.skipTest('build work/spin')
        args=[];exp=[]
        for h in [-6.,-1.8,-.7,-1.e-9,0.,1.e-11,.6,1.9,6.]:
            z=quad(lambda t:math.exp(h*t),-1.,1.)[0]
            for u in [.00003,.004,.13,.38,.82,.987,.99993]:
                x=brentq(lambda x:quad(lambda t:math.exp(h*t),-1.,x)[0]/z-u,-1.,1.)
                args.append([-1,h,u]);exp.append(x)
        np.testing.assert_allclose(run(args).ravel(),exp,atol=2.e-11,rtol=0.)

    def test_local(self):
        if not Path('work/spin').is_file():self.skipTest('build work/spin')
        rng=np.random.default_rng(903)
        rows=[];ans=[]
        for i in range(96):
            n=7+i;v=rng.normal(size=3);v/=np.linalg.norm(v)
            a=rng.normal(size=(n,3));a/=np.linalg.norm(a,axis=1)[:,None]
            j=i%n;u,p=rng.random(),rng.random()*2*math.pi
            rows.append([-2,n,6,*a.sum(0),*a[j],*v,u,p])
            m=np.delete(a,j,axis=0).sum(0);h=6.*(v@m)/n
            r=math.log((1-u)*math.exp(-h)+u*math.exp(h))/h
            ans.append((h,v,r,m))
        for b,(h,v,r,m) in zip(run(rows),ans):
            self.assertAlmostEqual(h,b[0],places=12)
            self.assertAlmostEqual(b[1:4]@v,r,places=10)
            self.assertAlmostEqual(np.linalg.norm(b[1:4]),1.,places=12)
            np.testing.assert_allclose(m+b[1:4],b[4:],atol=2.e-13)

    def test_covariance(self):
        from scipy.linalg import expm
        n=1024;T=s.budget(n)
        for a in s.define(n,T):
            V=np.eye(3)/3
            values=[.22,.35,.5]
            out=[];axes=[]
            for i,t in a['blocks']:
                z=np.array(a['axes'][i]);axes.append(z)
                M=2*np.outer(z,z)-np.eye(3)
                J=expm(M*t/n);S=np.linalg.solve(M,J@J-np.eye(3))/3
                V=J@V@J.T+S
                out.append([2*ndtr(-s.coordinate(v)*math.sqrt(n/(z@V@z))) for v in values])
            est,cdf=s.linear(a,n,T,values,8602,512)
            np.testing.assert_allclose(cdf,np.array(out).T,atol=1.e-12)
            self.assertTrue(np.all((est>=0)&(est<=1.)))
            if a['name']=='split':self.assertAlmostEqual(s.gram_transfer(axes),1./9.,places=14)
if __name__=='__main__':unittest.main()

"""Check the scalar and full normalized update, forecast kernel and label-only rule."""
from pathlib import Path
import sys,math,subprocess,unittest
import numpy as np
from scipy.special import roots_hermitenorm
from scipy.integrate import quad
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import evenlaw as law

class EvenTests(unittest.TestCase):
    def test_switch_reporting(self):
        from reflection_report import switches
        u=switches(np.array([2,2]),10,np.array([.3,.4]),100)
        self.assertEqual(u['switch'],.8)
        self.assertEqual(u['positive_fraction'],.2)
        self.assertAlmostEqual(u['switch_second_moment'],12.5)
        self.assertAlmostEqual(u['switch_rms'],math.sqrt(12.5))
    def test_step(self):
        if not Path('work/even').exists():self.skipTest('build work/even')
        f=law.formula();hdr=[f['a'],*f['p']]
        rng=np.random.default_rng(69137);cmd=[];out=[]
        for j in range(160):
            d=7+j%57;eta=.075/d
            w=rng.normal(size=d);w/=np.linalg.norm(w)
            x=rng.normal(size=d);y=law.pair(x[0],f)[0];m=w[0]
            z=x[0];u=(w@x-m*z)/math.sqrt(1.-m*m)
            chi=x@x-z*z-u*u
            s,ds=law.pair(w@x,f)
            row=w+eta*(y-s)*ds*x;row/=np.linalg.norm(row)
            cmd.append([-1,*hdr,m,z,u,chi,y,eta]);out.append([row[0],row[0]])
            cmd.append([-3,*hdr,d,y,eta,*w,*x]);out.append(row)
        y=rng.normal(size=251);band=[.1588,.922];simple=.925
        cmd.append([-2,*hdr,simple,1,*band,len(y),*y])
        mask=(y>=band[0])&(y<=band[1])
        out.extend([np.argsort(mask,kind='stable'),np.argsort(~mask,kind='stable'),np.arange(len(y)),
                    np.argsort(abs(y)<=simple,kind='stable')])
        answer=subprocess.check_output(['work/even'],input='\n'.join(' '.join(map(str,a)) for a in cmd)+'\n',text=True).splitlines()
        self.assertEqual(len(answer),len(out))
        for x,z in zip(answer,out):np.testing.assert_allclose(np.fromstring(x,sep=' '),z,rtol=1.e-12,atol=4.e-14)
    def test_kernel(self):
        f=law.formula()
        z,p=roots_hermitenorm(124);p/=math.sqrt(2*math.pi)
        y=law.pair(z,f)[0]
        for m in [-1.,-.85,-.04,.12,.5,.7,.92,.999999]:
            x=m*z[:,None]+math.sqrt(1.-m*m)*z[None,:]
            a=(p*y)@law.pair(x,f)[0]@p
            self.assertAlmostEqual(a,law.exact_kernel(f,m),places=10)
        for r in [.01,.1,1.,1.6]:
            self.assertAlmostEqual(2.-2.*float(law.exact_kernel(f,law.trigger(f,r))),r,places=10)
    def test_score_and_clock(self):
        f=law.formula();v=law.Inverse(f);c=.075
        q=v.bands(c,120);z=law.summarize(f,q,c)
        self.assertEqual(len(q),1)
        self.assertAlmostEqual(q[0][0],.15884194205359697,places=8)
        for x in [-1.,-.11,.16,.45,.91,.98,1.4,4.,7.]:
            root=v.roots(x)
            np.testing.assert_allclose(law.pair(root,f)[0],x,atol=8.e-12)
            self.assertEqual(v.rate(x,c)>0.,bool(law.region(x,q)))
        self.assertGreater(z[0]['gain'],law.price(f,c,[[-.925,.925]]))
        b=law.prediction(f,q,c,[.1],12,48,97)
        z1=b['levels'][0]
        self.assertAlmostEqual(z1['x'],law.trigger(f,.1),delta=1.e-6)
        # Independent derivative from a symmetric Taylor quotient.
        x,y,k=law.flow(f,q,c,12,48,301)
        self.assertAlmostEqual((8.*y[1]-y[2])/(6.*x[1]),z[0]['A'],delta=3.e-6)
        np.testing.assert_allclose(k,law.exact_kernel(f,x),atol=1.e-9)

if __name__=='__main__':unittest.main()

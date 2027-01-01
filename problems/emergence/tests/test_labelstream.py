"""Check a full three-arm trajectory against a literal in-memory Python permutation."""
import sys,subprocess,unittest
from pathlib import Path
import numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import labelorder as study
from labelclock import link,signal

class LabelStream(unittest.TestCase):
    def test_whole_schedules(self):
        if not Path('work/label').is_file():self.skipTest('build work/label')
        for k,d,T,B in [(5,13,227,98),(7,26,240,181),(5,17,127,126)]:
            p=dict(init=5892,gamma=.7,tests=130,validation=4887,checks=T)
            c=dict(d=d,teacher=signal(k,1.60),times=list(range(1,T+1)),index=0,T=T,
                prefix=B,eta=.047/d,seed=347156,threshold=1.18,contrast=.12)
            start=4;z=study.simulate(c,start,1,p)
            params=[-4,*study.header(c['teacher']),d,T,c['seed']+start]
            q=subprocess.check_output(['work/label'],text=True,input=' '.join(map(str,params))+'\n')
            X=np.fromstring(q.replace('\\n',' '),sep=' ').reshape(T,d)
            theta,w0=z['initial'][0]
            Y=link(X@theta,c['teacher'])[0]
            high=abs(Y[:B])>c['threshold']
            self.assertEqual(int(z['meta'][0,1]),np.count_nonzero(~high))
            self.assertTrue(high.any() and (~high).any())
            for r in range(3):
                seq=np.arange(T)
                if r<2:seq[:B]=np.argsort(high!=bool(r),kind='stable')
                a=1.;b=0.;w=w0.copy();obs=[]
                for i in seq:
                    x=X[i];s=w@x;g,h=link(s,c['teacher'])
                    e=Y[i]-a*s-b*g
                    step=c['eta']*e
                    a,b,w=a+step*s,b+step*p['gamma']**2*g,w+step*(a+b*h)*x
                    w/=np.linalg.norm(w)
                    obs.append((0.,w@theta,a,b))
                np.testing.assert_allclose(obs,z['path'][0,r],rtol=2.e-12,atol=3.e-13)
                np.testing.assert_allclose(np.r_[a,b,w],z['models'][0,r],rtol=2.e-12,atol=3.e-13)
            direct=np.cumsum(X*(Y*np.where(np.abs(Y)>c['threshold'],1.,-1.))[:,None],axis=0)
            direct/=np.linalg.norm(direct,axis=1)[:,None]
            np.testing.assert_allclose(direct@theta,z['path'][0,3,:,1],atol=5.e-13)
if __name__=='__main__':unittest.main()

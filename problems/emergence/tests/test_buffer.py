"""Permutation, full discrete update, and vanishing-window limit."""
from pathlib import Path
import sys,math,subprocess,unittest
import numpy as np
from scipy.special import ndtr
from scipy.integrate import quad
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from orderlaw import codebook,values
import bufferlaw as law

class CycleTests(unittest.TestCase):
    def test_conditional_fields(self):
        code=codebook()
        for m in (-.85,-.5,-.04,0.,.62,.9):
            s=math.sqrt(1-m*m)
            phi=lambda x:math.exp(-.5*x*x)/math.sqrt(2.*math.pi)
            for j,(K,N,T) in enumerate(law.fields(m,code)):
                lo,hi,p=(0.,1.,1.-law.p1) if j==0 else (1.,12.,law.p1)
                def mean(f):return 2*quad(lambda z:f(z)*phi(z),lo,hi)[0]/(p*code['scale'])
                z=mean(lambda x:x*(2*ndtr(x*m/s)-1.))
                n=mean(lambda x:x*m*(2*ndtr(x*m/s)-1.)+2*s*phi(x*m/s))
                self.assertAlmostEqual(z,T+N*m,places=11)
                self.assertAlmostEqual(n,N+T*m,places=11)
                self.assertAlmostEqual(mean(lambda x:x*x-1.)*code['scale'],K,places=11)
    def test_bracket(self):
        code=codebook();p=law.policy_parameters(.17,code)
        for a in (.05,.85,1.2):
            for m in (-.65,.27,.45):
                for orient in (1.,-1.):
                    v=[a,.2,0.,0.,0.,-.56,m]
                    def c(delta):
                        u=law.one(0,p,code,delta,v,orient,1)
                        return (u-v)/delta**2
                    scaled=2*c(.001)-c(.002)
                    self.assertAlmostEqual(scaled[-1],orient*law.amplitude(m,p),delta=4.e-8)
                    np.testing.assert_allclose(scaled[2:6],0.,atol=4.e-7)
    def test_cycle_and_sgd(self):
        if not Path('work/buffer').is_file():self.skipTest('build work/buffer')
        rng=np.random.default_rng(2917);d=17;B=54
        code=codebook();levels=values(code)
        lines=[];allstates=[];allorders=[]
        for i in range(16):
            X=rng.standard_normal((B,d));entries=rng.integers(0,len(levels),B)
            eps=rng.choice([-1,1],size=B);Y=1.+eps*levels[entries]
            bits=np.array([int(h).bit_count()%2 for h in entries])
            init=rng.standard_normal(2*d+2)*.16;eta=.018
            for direction in (-1,1):
                P=np.sign(X@init[d+2:])*eps
                ids=[]
                for half in (0,1):
                    for bit,s in [(0,1),(1,direction),(0,-1),(1,-direction)]:
                        ids.extend(np.flatnonzero((np.arange(B)//(B//2)==half)&(bits==bit)&(P==s*(-1)**half)))
                self.assertEqual(sorted(ids),list(range(B)))
                v=init.copy()
                for j in ids:
                    x=X[j];a,b=v[:2];U=1.+v[2:2+d]@x;W=v[2+d:]@x
                    v+=eta*(Y[j]-a*U-b*W)*np.r_[U,W,a*x,b*x]
                args=[-1,code['count'],code['scale'],code['span'],d,B,direction,eta,*init,*np.column_stack([X,Y]).ravel()]
                lines.append(' '.join(map(str,args)));allstates.append(v);allorders.append(ids)
        q=subprocess.check_output(['work/buffer'],text=True,input='\n'.join(lines)+'\n')
        z=np.array([np.fromstring(line,sep=' ') for line in q.splitlines()])
        np.testing.assert_array_equal(z[:,:B],allorders)
        np.testing.assert_allclose(z[:,B+1:],allstates,atol=4.e-14,rtol=4.e-14)
if __name__=='__main__':unittest.main()

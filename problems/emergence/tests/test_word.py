"""Independent checks for the measurable sign channel and the ordered response."""
import unittest,math,sys,itertools,subprocess
from pathlib import Path
import numpy as np
from scipy.special import eval_hermitenorm
from scipy.integrate import quad,solve_ivp
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import wordlaw as law
class WordTests(unittest.TestCase):
    def test_channel(self):
        F=law.teacher();M=law.conditional(F)
        l,h=math.sqrt(2*F['a']),math.sqrt(2*F['b'])
        def mean(f):
            return 2*quad(lambda x:math.exp(-.5*x*x)*f(x)/math.sqrt(2*math.pi),0.,13.,points=[l,h],epsabs=1.e-12)[0]
        y=lambda z:float(law.target(np.array([z]),F)[0])
        for j in [1,3,5]:
            r=mean(lambda x:y(x)*eval_hermitenorm(j,x))
            if j<5:self.assertAlmostEqual(r,0.,places=10)
            else:self.assertGreater(abs(r),.1)
        for i,q in enumerate([lambda x:1.,lambda x:x*y(x),lambda x:x*x,lambda x:y(x)**2]):
            self.assertAlmostEqual(mean(lambda x:(abs(y(x))>1.)*q(x)),M[0,i],places=10)
            self.assertAlmostEqual(mean(q),M[:,i].sum(),places=10)
    def test_exact_words(self):
        if not Path('work/word').is_file():self.skipTest('build work/word')
        Y=np.random.default_rng(79123).standard_normal(67)
        args=[];expected=[]
        for n in range(1,4):
            for flip,t in enumerate(law.words(n)):
                parts=[np.flatnonzero(abs(Y)>1.),np.flatnonzero(abs(Y)<=1.)];q=1<<(n-1)
                for rot in range(q):
                    pos=[rot,rot];ids=[]
                    for c in t:
                        bit=int(c=='B');j=pos[bit]%q;pos[bit]+=1
                        x=parts[bit];ids.extend(x[j*len(x)//q:(j+1)*len(x)//q])
                    self.assertEqual(sorted(ids),list(range(len(Y))))
                    expected.append(ids)
                    args.append(' '.join(map(str,[-1,n,flip,rot,len(Y),*Y])))
        r=subprocess.check_output(['work/word'],text=True,input='\n'.join(args)+'\n')
        np.testing.assert_array_equal(np.array([np.fromstring(v,sep=' ') for v in r.splitlines()]),expected)
    def test_flow(self):
        F=law.teacher();M=law.conditional(F)
        for rho in [.65,.8,1.,1.25]:
            for c in (.2,.4):
                for n in (1,2,3):
                    vals=[]
                    for txt in law.words(n):
                        x=np.array([0.,1./rho,rho*rho])
                        for ch in txt:
                            p,C,D,I=M[int(ch=='B')]
                            def ode(t,x):
                                s,a,h=x
                                return np.array([a*C-a*a*s*D,s*C-a*(s*s*D+h*p),
                                      -2*a*a*p*h+c*a*a*(I-2*a*s*C+a*a*(s*s*D+p*h))])/p
                            x=solve_ivp(ode,(0.,1.2*p/(1<<(n-1))),x,method='DOP853',rtol=1.e-12,atol=1.e-15).y[:,-1]
                        vals.append(x)
                    np.testing.assert_allclose(law.predict(M,c,rho,1.2,n,80)[0],vals,rtol=5.e-8,atol=1.e-9)
    def test_short_coefficient(self):
        M=law.conditional(law.teacher())
        for n in (1,2,3):
            for rho in (.68,1.,1.35):
                for c in (0.,.24):
                    def ren(t):return law.predict(M,c,rho,t,n,6)[1]/t**(n+1)
                    a=ren(.008);b=ren(.004);q=ren(.002)
                    val=(8*q-6*b+a)/3
                    exact=law.asymptote(M,c,rho,1.)[n-1]
                    self.assertAlmostEqual(val,exact,delta=5.e-6)
if __name__=='__main__':unittest.main()

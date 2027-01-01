"""Independent enumeration, microscopic test cases and information counterexamples."""
from pathlib import Path
import itertools,math,sys,unittest
import numpy as np
from scipy.special import ndtr
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import quota,spinlaw,relaylaw

class QuotaTests(unittest.TestCase):
    def test_enumeration(self):
        rng=np.random.default_rng(7134)
        for trial in range(24):
            m=4
            cost=np.triu(rng.integers(0,6,size=(m,m)),1)/16;cost+=cost.T
            gain=rng.integers(1,15,m)/16
            # A first-visit list plus a shortest path to each next vertex
            # uses at most 1+1+2+3=7 vertices for 4 types. Equivalently,
            # between new visits one can remove any repeated vertices.
            for contiguous in [False,True]:
                v=quota.solve(list(range(m)),gain,cost.tolist(),contiguous=contiguous)
                best=float('inf')
                def visit(i,path,price,seen):
                    nonlocal best
                    best=min(best,(.5+price)/sum(gain[j] for j in seen))
                    if len(path)==7:return
                    for j in range(m):
                        if j==i or (contiguous and j in seen):continue
                        visit(j,path+[j],price+cost[i,j],seen|{j})
                for i in range(m):visit(i,[i],0.,{i})
                self.assertAlmostEqual(best,v['critical'],places=12)

    def test_models(self):
        for a in [0.,.05,.125,1./6.,.2,.25,.5,1.,None]:
            x=a if a is not None else np.inf
            self.assertAlmostEqual(quota.star(a)['critical'],min(2./3.,.5+x))
            self.assertAlmostEqual(quota.star(a,True)['critical'],2./3.)
            self.assertAlmostEqual(quota.two_pairs(a)['critical'],min(1.,.5+x))
        self.assertAlmostEqual(quota.star()['product'],1/9,places=14)
        self.assertEqual(quota.star()['walk'].count('v'),2)
        for a in [.07,.25,.58,.83,1.13]:
            opt=quota.two_pairs(0.,a)
            self.assertAlmostEqual(opt['product'],max(relaylaw.gain(a),relaylaw.gain(math.pi/2-a)),places=13)
        # The prefix of x,v,y,z in a budget of log n sweeps has product 1/3.
        # Its third endpoint becomes certain under the leading law.
        for logn in [32.,64.]:
            h=3.*spinlaw.coordinate(.35)*math.sqrt(1.5)*math.exp(-.25*logn)
            self.assertGreater(2.*ndtr(-h),.999)

    def test_conditional_order(self):
        # Observing a bit identifying the better starting axis violates the
        # advance-information restriction. The difference persists as n grows.
        rng=np.random.default_rng(3941);G=rng.standard_normal((100000,2))
        y=G@np.array([[1.,.5],[0.,math.sqrt(.75)]])
        prior=2.*ndtr(-1.)
        self.assertLess(abs(np.mean(abs(y[:,0])>=1.)-prior),.01)
        self.assertGreater(np.mean(np.max(abs(y),axis=1)>=1.)-prior,.12)

    def test_regularity(self):
        # A uniform cubic approximation at zero alone cannot justify a global
        # Lipschitz comparison when the transverse transition layer shrinks.
        x=.5
        for n in [100,1000]:
            a=1.-x*x*(1.-math.exp(-1.))
            self.assertGreater((1.-a)*n*n,n)
            self.assertAlmostEqual(1.-x*x*(1.-math.exp(-n*n)),.75)
if __name__=='__main__':unittest.main()

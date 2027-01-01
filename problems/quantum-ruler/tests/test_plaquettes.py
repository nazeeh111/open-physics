"""Independent small-system tests for magnetometry and adjacent rung marginals."""
from fractions import Fraction as Q
import unittest
import numpy as np

from quantum_ruler.plaquettes import (costs, _vertices, _above, _trimer,
                                     direct, polarization)
from quantum_ruler.catalog import bpcb_row


def spins(i):
    z=np.diag([.5,-.5])
    x=np.array([[0,.5],[.5,0]])
    y=np.array([[0,-.5j],[.5j,0]])
    return [np.kron(np.kron(np.eye(1<<i),op),np.eye(8>>i)) for op in (x,y,z)]


S=list(map(spins,range(4)))


def pair(i,j):
    return sum(x@y for x,y in zip(S[i],S[j])).real


def four(j,r,h):
    return (j*(pair(0,2)+pair(1,3))+r/2*(pair(0,1)+pair(2,3))
            - h/2*sum(s[-1] for s in S))


def arrange(h,side):
    ix=tuple(side)+tuple(i for i in range(4) if i not in side)
    u=1<<len(side)
    return h.reshape((2,)*8).transpose(ix+tuple(i+4 for i in ix)).reshape(u,16//u,u,16//u)


class Plaquettes(unittest.TestCase):
    def test_weights(self):
        j,r,h=map(Q,('3.54','12.67','9.5'))
        b,g=costs(j,r,h)
        mat=four(float(j),float(r),float(h))
        value=np.linalg.eigvalsh(mat)[0]/2
        self.assertLess(float(g), value)
        self.assertGreater(float(g)+.0000051,value)
        self.assertAlmostEqual(float(b),-4.77144352932)
        self.assertEqual(direct(b)['test'],'unresolved')
        self.assertEqual(direct(b-Q(1,1000))['test'],'excluded')
        self.assertEqual(direct(Q('-4.85'))['genuine_four_spin_fraction_lower'],'0.17583537')
        with self.assertRaises(ValueError):
            direct(Q('-5.5'))
        center=arrange(mat,[0])
        for t in np.linspace(0,np.pi,31):
            vec=np.array([np.cos(t/2),np.sin(t/2)])
            m=np.einsum('a,abcd,c->bd',vec,center,vec)
            x,z=Q(float(np.sin(t))),Q(float(np.cos(t)))
            d,a=_trimer(j,r,h,x,z)
            # The full Kronecker construction is spin up first, site 1
            # most significant. The proof uses up=1 and site 1 least significant.
            ix=[7-int(format(i,'03b')[::-1],2) for i in range(8)]
            np.testing.assert_allclose(np.array(a,dtype=float)/d,m[np.ix_(ix,ix)],atol=1e-12)
            self.assertTrue(_above((d,a),2*b))

    def test_rational_polygon(self):
        p=np.array(list(_vertices()),dtype=float)
        # Equivalent to the tangent equations at t = j/4.
        for i,x in enumerate(p[::2]):
            for t in (i/4,(i+1)/4):
                self.assertAlmostEqual(float(x@np.array([2*t,1-t*t])),1+t*t)
        for theta in np.linspace(0,np.pi,300):
            v=np.array([np.sin(theta),np.cos(theta)])
            self.assertGreaterEqual(max(p@v),1-1e-13)

    def test_all_seven_cuts(self):
        for h in map(Q,('0','8.6','9.5','10.302')):
            mat=four(3.54,12.67,float(h))
            b,g=costs(Q('3.54'),Q('12.67'),h)
            self.assertLess(g,b)
            rng=np.random.default_rng(43919)
            for cut in [(0,),(1,),(2,),(3,),(0,1),(0,2),(0,3)]:
                a=arrange(mat,cut)
                x=rng.normal(size=(6,len(a)))+1j*rng.normal(size=(6,len(a)))
                x/=np.linalg.norm(x,axis=1)[:,None]
                # Coordinate descent aims directly at a counterexample.
                for _ in range(20):
                    m=np.einsum('ia,abcd,ic->ibd',x.conj(),a,x)
                    y=np.linalg.eigh(m)[1][:,:,0]
                    m=np.einsum('ib,abcd,id->iac',y.conj(),a,y)
                    e,v=np.linalg.eigh(m)
                    x=v[:,:,0]
                self.assertGreaterEqual(float(e.min()/2)+1e-10,float(b))

    def test_polarization(self):
        self.assertEqual(polarization(Q("0.8"))['mean_concurrence_upper'],"0.600000000")
        self.assertEqual(polarization(Q("0.8"),axial=True)['mean_concurrence_upper'],"0.200000000")
        self.assertEqual(polarization(Q("0.4"),Q("-.25"))["mean_concurrence_lower"],"0.200000000")
        with self.assertRaises(ValueError):
            polarization(Q(".8"),Q("-.25"))
        rng=np.random.default_rng(4362)
        for _ in range(500):
            z=rng.normal(size=4)+1j*rng.normal(size=4)
            a,b,c,d=z/np.linalg.norm(z)
            con=2*abs(a*d-b*c)
            m=abs(abs(a)**2-abs(d)**2)
            f=abs(b-c)**2/2
            for x in (0,.2,.51,.86,1):
                self.assertLessEqual(2*(f+x*m),1+x*x+(1-x*x)*con+1e-12)
            bounds=polarization(Q(float(m)),Q(float(.25-f)))
            self.assertLessEqual(float(bounds["mean_concurrence_lower"]),con+1e-10)
            self.assertLessEqual(con,float(bounds["mean_concurrence_upper"])+1e-10)

    def test_model(self):
        a=bpcb_row(Q(".35"),[Q(6),Q(7)])
        self.assertTrue(all(x["four_spin_test"]=="excluded" for x in a))
        self.assertGreater(Q(a[1]['four_spin_weight_lower']),Q(".1"))
        self.assertGreater(Q(a[1]['mean_concurrence_lower']),Q(".38"))
        self.assertEqual(bpcb_row(Q("2.5"),[Q('6.5')])[0]['four_spin_test'],"unresolved")

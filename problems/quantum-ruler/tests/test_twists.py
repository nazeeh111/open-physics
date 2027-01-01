"""Independent Pauli construction and field-angle checks for the twisted model."""
from fractions import Fraction as Q
from math import sin,cos
import unittest

import numpy as np

from quantum_ruler import twists
from quantum_ruler.geometry import constants
from tools.twists import (SCALE, full_plaquette, trimer, pressure_lower,
                          reference_matrix, check_floor)


def operators(n):
    # Conventional spin-up basis and big-endian site order, in contrast
    # to the integer proof engine.
    h=[np.array([[0,1],[1,0]])/2,np.array([[0,-1j],[1j,0]])/2,np.diag([.5,-.5])]
    return [[np.kron(np.eye(1<<i),np.kron(s,np.eye(1<<(n-1-i)))) for s in h] for i in range(n)]


def reference(w,xy,zz,dm,r,fx,fz):
    s=operators(2*w)
    a=-sum(fx*v[0]+fz*v[2] for v in s).astype(complex)
    for i in range(w):
        a+=r*sum(u@v for u,v in zip(s[2*i],s[2*i+1]))
    for i in range(2*w-2):
        x,y,z=s[i]
        u,v,t=s[i+2]
        a+=xy*(x@u+y@v)+zz*z@t+(-1)**i*dm*(x@v-y@u)
    return a


def pauli_order(scaled):
    # Unpack realification, reverse bit order and complement all bits.
    n=len(scaled)//2
    a=(scaled[:n,:n]+1j*scaled[n:,:n])/SCALE
    ix=[n-1-int(format(i,'0'+str(n.bit_length()-1)+'b')[::-1],2) for i in range(n)]
    return a[np.ix_(ix,ix)]


class Twisted(unittest.TestCase):
    def test_geometry(self):
        check_floor()
        cfg=constants()
        self.assertLess(Q(cfg['twist_upper']),min(twists.split_thresholds(twists.HMAX).values()))
        for h in [Q(0),Q(6),Q("6.75"),Q(7)]:
            self.assertEqual(twists.anisotropic(h)['four_spin_test'],'excluded')
        self.assertEqual(twists.anisotropic(Q("6.75"),Q(".04"))['four_spin_test'],'excluded')
        self.assertEqual(twists.anisotropic(Q(7),Q(".01"))['four_spin_test'],'unresolved')

    def test_spin_direct(self):
        fx,fz=Q("6.4"),Q('5.2')
        k,r,c,d=map(float,(twists.J,twists.R,twists.COS,twists.SIN))
        mat=reference(2,k*c,k,k*d,r/2,float(fx)/2,float(fz)/2)
        scaled,err=full_plaquette(fx,fz)
        self.assertLess(np.linalg.norm(pauli_order(scaled)-mat,2),float(err))
        v=np.array([.56+.3j,-.6+.25j])
        v/=np.linalg.norm(v)
        direction=[Q(float(np.real(2*v.conj()@s@v))) for s in operators(1)[0]]
        m,err,bias=trimer((fx,fz),direction)
        reduced=np.einsum("a,abcd,c->bd",v.conj(),mat.reshape(2,8,2,8),v)
        self.assertLess(np.linalg.norm(pauli_order(m)+float(bias)*np.eye(8)-reduced,2),float(err))

    def test_free_energy(self):
        j,d,a,r=(Q("3.54"),Q("1.46"),Q(".151"),Q("12.76"))
        vx,vz=list(twists.polygon(12))[-1]
        fx,fz=twists.SHIFT*vx,twists.SHIFT*vz
        yy=1.5*float(j-a-twists.J*twists.COS)
        zz=1.5*float(j+a-twists.J)
        dm=1.5*float(d-twists.J*twists.SIN)
        h=reference(3,yy,zz,dm,float(r-twists.R),float(fx),float(fz))
        E=np.linalg.eigvalsh(h)
        f=-.35/6*np.log(np.exp(-E/.35).sum())
        p,err=reference_matrix(j,d,a,r,fx,fz)
        self.assertLess(np.linalg.norm(pauli_order(p)-h,2),float(err))
        calc=pressure_lower(p,err)
        self.assertTrue(0<=f-float(calc)<.00004)
        l,u=map(Q,constants()['field_trial'])
        self.assertLess(l*(j-a/3)+u*r-calc,Q(constants()['twist_upper']))

    def test_physical_fit(self):
        from quantum_ruler.catalog import B
        box=B["alternative_anisotropy_K"]
        j,d,q,r=twists.BOX
        self.assertEqual(tuple(map(Q,box["leg"])),j)
        self.assertEqual(tuple(map(Q,box["D"])),d)
        self.assertEqual(tuple(map(Q,box["rung"])),r)
        self.assertEqual(Q(box["reference_zero_field_T_K"]),twists.TEMP)
        self.assertLess(q[0],d[0]*d[0]/(4*j[1]))
        self.assertGreater(q[1],d[1]*d[1]/(4*j[0]))

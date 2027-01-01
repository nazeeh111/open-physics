"""Independent spin-basis and scalar tests for the zero-field pair theorem."""
from copy import deepcopy
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from math import log
from pathlib import Path
import unittest

import numpy as np

from quantum_ruler import pair_grid as ledger, pair_map as pairs
from quantum_ruler.spectra import read_json
from tools import transfer as tr, offset_bounds as warm


def matrix(n,x,y,periodic=True):
    """Full Pauli construction, independent of projection and connector code."""
    paulis=(np.array([[0,1],[1,0]]),np.array([[0,-1],[1,0]]),np.diag([1,-1]))
    def embed(i,j,p):
        a=1
        for site in reversed(range(2*n)):
            a=np.kron(a,p if site in (i,j) else np.eye(2))
        return a
    def op(i,j):
        # The second term is -Ytilde otimes Ytilde since Ytilde is real.
        xx,yy,zz=(embed(i,j,p) for p in paulis)
        return (xx-yy+zz)/4
    h=sum(y*op(2*k,2*k+1) for k in range(n))
    for i in range(n if periodic else n-1):
        for a in range(2):
            h+=x*op(2*i+a,2*((i+1)%n)+a)
    return h,op


class Ranges(unittest.TestCase):
    def test_graph_and_stability(self):
        for t in ('.07','.1'):
            row=pairs.table(Q(t))
            self.assertEqual(row['pairs']['leg']['status'],'entangled')
            self.assertEqual(row['pairs']['rung']['status'],'entangled')
            for key in ('far_leg','far_cross','same_sublattice'):
                self.assertEqual(row['pairs'][key]['status'],'separable')
        q=pairs.table(Q('.07'))
        self.assertEqual(q['rectangle_columns_lower'],193)
        self.assertEqual(q['pairs']['leg']['concurrence_interval'][0],'0.2813722')
        self.assertEqual(q['pairs']['rung']['concurrence_interval'][0],'0.0149990')
        self.assertLess(Q('1.208')*Q('.0033'),Q(1,4)-pairs.OTHER)
        self.assertEqual(pairs.table(Q("1.5"))["pairs"]["rung"]["status"],"open")
        self.assertEqual(pairs.table(Q("1.5"))["pairs"]["leg"]["status"],"entangled")
        for t,status in (('11.999','open'),('12','separable')):
            self.assertEqual(pairs.table(Q(t))['pairs']['rung']['status'],status)
        self.assertEqual(pairs.table(Q('14.99'))['pairs']['leg']['status'],'open')
        self.assertEqual(pairs.table(Q(15))['graph'],'all pairs separable')

    def test_report_and_input(self):
        src=read_json(Path(__file__).resolve().parents[1]/"examples"/"pair-map.json")
        v=pairs.report(src)
        self.assertEqual(v["selected"]["category"],"far_cross")
        self.assertEqual(pairs.report(src,v),v)
        wrong=deepcopy(v)
        wrong["selected"]["status"]="entangled"
        with self.assertRaises(ValueError):
            pairs.report(src,wrong)
        for key,x in (('kind','measurement'),('normalization','generic'),('temperature_K','0'),
                      ('column_offset',True),('column_offset',-1),('same_leg',1),('field',0)):
            with self.assertRaises(ValueError):
                pairs.report(dict(src,**{key:x}))
        with self.assertRaises(ValueError):
            pairs.classify(0,True)
        for d in range(1,89):
            for same in (False,True):
                k=pairs.classify(d,same)
                self.assertEqual(k=='same_sublattice',(d+int(not same))%2==0)
        self.assertEqual(pairs.classify(0,False),"rung")
        self.assertEqual(pairs.classify(1,True),"leg")
        self.assertEqual(pairs.classify(10**40+1,True),"far_leg")

    def test_reflected_correlations(self):
        for x,y in ((1.13,.61),(2.,1.2)):
            h,op=matrix(4,x,y)
            e,v=np.linalg.eigh(h)
            w=np.exp(-e)
            rho=(v*(w/w.sum()))@v.T
            def corr(i,j):return -np.sum(rho*op(i,j))
            a1=corr(0,2)
            b0=corr(0,1)
            self.assertGreater(a1,0)
            self.assertGreater(b0,0)
            for j in range(1,8):
                d,leg=divmod(j,2)
                val=corr(0,j)
                self.assertGreaterEqual((-1)**(d+leg+1)*val,-1e-12)
                if d:self.assertLessEqual(abs(val),a1+1e-12)
                if leg:self.assertLessEqual(abs(val),b0+1e-12)
            reflected=[[corr(i,2*(3-j//2)+j%2) for j in range(4)] for i in range(4)]
            self.assertGreaterEqual(min(np.linalg.eigvalsh(reflected)),-1e-12)

    def test_sections_and_steps(self):
        r=Q('.575')
        for n in (2,3,4):
            h,_=matrix(n,1.,float(r),False)
            e=np.linalg.eigvalsh(h)
            lo,hi=tr.spectrum(n,r)
            self.assertTrue(np.all(np.sort(lo)/1e7<=e+1e-12))
            self.assertTrue(np.all(np.sort(hi)/1e7>=e-1e-12))
            a,b=tr.log_grid(hi,False),tr.log_grid(lo,True)
            for j in (0,1,16,77,128):
                expect=log(np.exp(-e*j/16).sum())
                self.assertLessEqual(float(a[j]),expect+1e-12)
                self.assertGreaterEqual(float(b[j]),expect-1e-12)
            if n%2==0:
                result=warm.log_z(n,Q(1),r)
                self.assertGreaterEqual((-1)**(n//2+1)*(float(result)-log(np.exp(-e).sum())),-1e-12)
        with localcontext() as ctx:
            ctx.prec=85
            for t in (0,1,300000,1415926,10**7,64*10**7):
                a=(-Decimal(t)/160000000).exp()*(1<<31)
                self.assertTrue(tr._step(t,False)<=a<=tr._step(t,True))
            for t in (-64,-43,-1,0,3,40,64):
                a=Decimal(t).exp()*ledger.SCALE
                self.assertTrue(ledger.exp_bound(Q(t),False)<=a<=ledger.exp_bound(Q(t),True))

    def test_tilt_graph(self):
        for t,z in ledger.KINDS.values():
            r=Q('.54')
            edges,perms,unit=tr.graph(8,r,t,z,True)
            self.assertEqual(len(perms),8)
            self.assertEqual(sum(j for _,_,j in edges)/Q(unit),8*(2+r+t+2*z))
            def coupling(i,j):
                return sum(Q(v,unit) for a,b,v in edges if {a,b}=={i,j})
            for cell in range(4):
                for leg in (0,1):
                    a=[4*cell+2+leg,4*cell+(1-leg)]
                    b=[(4*cell+4+leg)%16,(4*cell+6+(1-leg))%16]
                    self.assertEqual([[coupling(u,v) for v in b] for u in a],[[1,z],[z,t]])
            for i,j,_ in edges:
                self.assertTrue((i//2+i%2+j//2+j%2)%2)
        with self.assertRaises(ValueError):
            tr.graph(8,Q(1,2),Q('.0399'),Q('.2'),True)

    def test_all_cells_and_bad_pressure(self):
        upper,sections=ledger.read_table()
        result=ledger.validate(upper,sections,False)
        self.assertEqual(sum(v['boxes'] for v in result.values()),896)
        self.assertGreater(Q(result['long']['polynomial_lower']),Q('.0119'))
        self.assertGreater(Q(result['diagonal']['polynomial_lower']),Q('.0282'))
        # The bad value sits at an interior centroid, away from both trial limits.
        lo,hi=sections[109][6]
        lo[17]-=10
        self.assertLess(ledger.box(upper['long'],sections,Q('.175'),108,16),0)
        with self.assertRaises(ArithmeticError):
            tr.check_sections({j:[dict(q) for q in v] for j,v in sections[108].items()},sections[124])


if __name__=='__main__':
    unittest.main()

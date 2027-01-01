"""Numerical stress tests and sharp checks for the spin-orbital ratio."""
from fractions import Fraction as Q
import itertools
import unittest
import numpy as np
from quantum_ruler.catalog import SOURCES
from quantum_ruler.directions import cap
from quantum_ruler.moments import depth, moment, study, moment_report
from quantum_ruler.spectra import read_json
from pathlib import Path


def local_ops():
    # Basis |0>, |up>, |down>, |up down>.
    x = np.zeros((4,4),complex)
    x[1,2]=x[2,1]=.5
    y=x.copy()
    y[1,2],y[2,1]=-.5j,.5j
    z=np.diag([0.,.5,-.5,0.])
    return (x,y,z)


def act(tensor,op,site):
    return np.moveaxis(np.tensordot(op,tensor,axes=(1,site)),0,site)


class Orbital(unittest.TestCase):
    def test_moment_cancellation_in_coherent_sectors(self):
        for k in (1,2,3,4):
            gen=np.random.default_rng(k)
            p=np.diag([0,1,1,0])
            for op in local_ops():
                np.testing.assert_allclose(4*op@op,p)
            for _ in range(6):
                psi=(gen.standard_normal((4,)*k)+1j*gen.standard_normal((4,)*k))
                psi/=np.linalg.norm(psi)
                active=sum(np.vdot(psi,act(psi,p,i)).real for i in range(k))
                phase=gen.uniform(-3.14,3.14,k)
                f=0
                for axes,op in enumerate(local_ops(),1):
                    for v in (np.cos(phase),np.sin(phase)):
                        out=sum(v[i]*act(psi,op,i) for i in range(k))
                        f+=4*(np.vdot(out,out).real-abs(np.vdot(psi,out))**2)
                    self.assertLessEqual(f/(axes*active),float(cap(k,axes,True))+1e-12)

    def test_singleton_needs_larger_cap(self):
        # A small coherent spin amplitude in a single site can exceed 2/3.
        p=Q(1,100)
        signal=1-p/3
        self.assertGreater(signal,cap(1,3))
        self.assertEqual(depth(signal,False,"trace"),1)

    def test_thresholds(self):
        for label in ("one","two","trace","star","star-box"):
            from quantum_ruler.directions import size_cap,sensor
            for k in range(1,26):
                bound=size_cap(k,sensor(label),True)
                self.assertEqual(depth(bound,False,label),k)
                self.assertEqual(depth(bound,True,label),k+1)
        self.assertEqual(moment(Q(6),"trace",strict=True)["depth_lower"],15)
        self.assertEqual(moment(Q(4),"trace",strict=True)["depth_lower"],9)
        self.assertEqual(moment(Q(6),"trace",strict=False)["depth_lower"],14)
        self.assertEqual(moment(Q(6),"trace",strict=True,tail=Q(1,10000))["depth_lower"],14)

    def test_missing_total_can_create_false_positive(self):
        # A singlet dimer has f_Q/N=2 at pi and the exact k=2 cap is 2.
        naive=moment(Q(5,2),"trace")
        corrected=moment(Q(5,2),"trace",tail=Q(1,4))
        self.assertEqual(cap(3,3,regional=True),Q(19,9))
        self.assertEqual(cap(3,3),2)
        self.assertEqual(naive["depth_lower"],4)
        self.assertEqual(corrected["depth_lower"],2)
        self.assertEqual(corrected["ratio_lower"],"2")

    def test_archival_thresholds(self):
        r=study(SOURCES["sr2cuo3"])
        self.assertEqual([x['depth_lower'] for x in r["rows"][0]["bounds"]],[7,11,15])
        self.assertEqual([x['depth_lower'] for x in r["rows"][7]["bounds"]],[5,7,9])
        self.assertEqual([x['depth_lower'] for x in r["rows"][4]["bounds"]],[5,8,11])
        self.assertEqual(r["rows"][0]["bounds"][2]["span_nm_if_one_chain"],"5.460")
        data=read_json(Path("examples/orbital.json"))
        result=moment_report(data)
        self.assertEqual(result["ratio_lower"],"36/11")
        self.assertEqual(result["depth_lower"],6)
        with self.assertRaises(ValueError):
            moment_report(data,None)
        result["depth_lower"]=6.0
        with self.assertRaises(ValueError):
            moment_report(data,result)

    def test_unresolved_and_invalid(self):
        for debit,retain in itertools.product([Q(7),Q(4)], [Q(0),Q(1)]):
            r=moment(Q(4),"trace",strict=True,debit=debit,retain=retain)
            self.assertEqual(r["depth_lower"],1)
            self.assertEqual(r["ratio_strict"],debit==4 and retain>0)
        for bad in (dict(tail=Q(-1)),dict(retain=Q(2)),dict(strict=1),dict(debit=.1)):
            with self.assertRaises(ValueError):
                moment(Q(4),"trace",**bad)

from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations
import math
from pathlib import Path
import random
import unittest
import numpy as np

from quantum_ruler import linear
from quantum_ruler.spectra import analyze, cos_range, read_json, thermal_floor, verify
from quantum_ruler.counts import count_report, poisson_window, reduce_counts


def example(name):
    return read_json(Path("examples")/(name+".json"))


class Spectra(unittest.TestCase):
    def test_archive_inputs(self):
        for name, status in [('contrast','excluded'),('unknown','unresolved'),('copper','excluded')]:
            data=example(name)
            proof=analyze(data)
            self.assertEqual(proof["status"],status)
            self.assertTrue(verify(data,proof))
            self.assertEqual(proof,read_json(Path("reports")/(name+".json")))
        q=analyze(example("copper"))
        self.assertEqual(q["offsets"]["0"]["entangled_pair_fraction_lower"],"1/2")
        self.assertNotIn('filtered_lower',q['offsets']['0'])
        self.assertEqual(analyze(example('unknown'))['offsets']['0']['filtered_lower'],"0")

    def test_no_forgery(self):
        data=example('contrast')
        proof=analyze(data)
        other=deepcopy(proof)
        other['certificates']['0:filtered']['multipliers'][0]='-1'
        with self.assertRaises(ValueError):
            verify(data,other)
        data["source"]="new sample"
        with self.assertRaises(ValueError):
            verify(data,proof)

    def test_counted(self):
        data=example('counts')
        proof=count_report(data)
        self.assertEqual(proof,read_json(Path('reports/counts.json')))
        count_report(data,proof)
        self.assertEqual(proof["spectrum_report"]["status"],"excluded")
        self.assertGreater(Q(proof["spectrum_report"]["offsets"]["0"]
                             ["common_factor_fraction_lower"]),Q('.07'))
        self.assertGreaterEqual(math.exp(proof["tail_parameter"]),800)
        data["observations"][0]["foreground"]+=1000
        with self.assertRaises(ValueError):
            count_report(data,proof)

    def test_inconsistent(self):
        data=example('contrast')
        data['observations'][0]['bounds']=[2,3]
        proof=analyze(data)
        self.assertEqual(proof['status'],'inconsistent')
        verify(data,proof)
        proof['certificates']['0:filtered']['multipliers']=['0']*7
        with self.assertRaises(ValueError):
            verify(data,proof)

    def test_robustness_guards(self):
        for key, value in [('temperature_upper_K',0),('distances',[0,0]),('state','unknown'),
                           ('components','unpolarized'),('geometry','ladderr'),('distances',[])]:
            data=example('contrast')
            data[key]=value
            with self.assertRaises(ValueError):
                analyze(data)
        data=example('contrast')
        data['cells'][-1]['min_abs_E_meV']="0.01"
        with self.assertRaises(ValueError):
            analyze(data)
        for key in ('e','ou'):
            data=example('contrast')
            del data['observations'][0]['response'][key]
            with self.assertRaises(ValueError):
                analyze(data)
        data=example('counts')
        data['observations'][0]['background']=0.2
        with self.assertRaises(ValueError):
            reduce_counts(data)

    def test_resolution_loses_the_verdict(self):
        data=example('contrast')
        for cell in data['cells']:
            cell['min_abs_E_meV']=0
        self.assertEqual(analyze(data)['status'],'unresolved')
        data=example('contrast')
        for ob in data['observations']:
            for key in ob['response']:
                ob['response'][key]=[0,1]
        self.assertEqual(analyze(data)['status'],'unresolved')
        data=example('contrast')
        data['temperature_upper_K']='4'
        self.assertEqual(analyze(data)['status'],'unresolved')

    def test_purely_classical_adversary(self):
        # Classical randomly oriented antiparallel product spins have g=-1/4.
        data=example('copper')
        data['observations'][0]['bounds']=['1/4','1/4']
        self.assertEqual(analyze(data)['status'],'unresolved')

    def test_long_pair(self):
        # A chain correlation functional for a dimer matching at distance 3.
        data=example('copper')
        data.update(geometry='chain',distances=[3],state='static-only')
        data['cells']=[
            dict(id='p',channel='chain',q_pi=['1/3','1/3'],min_abs_E_meV=0),
            dict(id='u',channel='chain',q_pi=[0,2],min_abs_E_meV=0,unseen=True)]
        data['observations']=[dict(id='q',response={'u':[0,0],'p':[1,1]},
                                   bounds=['.18','.20'])]
        q=analyze(data)
        self.assertEqual(Q(q['offsets']['3']['entangled_pair_fraction_lower']),Q('.16'))
        self.assertTrue(verify(data,q))

    def test_nonlocal_unentangled_marginals(self):
        # Four spins ordered A1, A2, B1, B2. Every pair across legs is
        # separable, yet a thermal QFI test rules out a leg product.
        sing = np.array([0,1,-1,0])/np.sqrt(2)
        mid = np.array([0,1,1,0])/np.sqrt(2)
        up,dn = np.eye(4)[0],np.eye(4)[3]
        pair = np.kron(up,dn)+np.kron(dn,up)-np.kron(mid,mid)
        ss = np.kron(sing,sing)
        def spin(site):
            m=np.array([[1.]])
            for j in range(4):
                m=np.kron(m,np.diag([.5,-.5]) if site==j else np.eye(2))
            return m
        s=list(map(spin,range(4)))
        trip=pair/np.sqrt(3)
        # Fix the sign of the triplet basis by the exchange matrix element.
        off=3*ss@(s[0]@s[2]+s[1]@s[3])@trip
        self.assertAlmostEqual(abs(off),math.sqrt(3)/2)
        psi=(ss-np.sign(off)*pair/12)/math.sqrt(49/48)
        q=math.exp(-.5/(.08617333262*.3))
        rho=(q*np.eye(16)+(1-q)*np.outer(psi,psi))/(1+15*q)
        for i in (0,1):
            for j in (2,3):
                order=[i,j]+[k for k in range(4) if k not in {i,j}]
                axes=order+[4+k for k in order]
                reduced=np.trace(rho.reshape([2]*8).transpose(axes).reshape(4,4,4,4),axis1=1,axis2=3)
                pt=reduced.reshape(2,2,2,2).transpose(0,3,2,1).reshape(4,4)
                self.assertGreater(np.linalg.eigvalsh(pt).min(),.02)
        g=3*psi@s[0]@s[2]@psi
        self.assertAlmostEqual(g,-13/98)
        odd=(.25-g/3)*(1+q)/(1+15*q)
        even=(.25+g/3)*(1+q)/(1+15*q)
        for v,o in zip([.95*odd+.05*even,.05*odd+.95*even],example('contrast')['observations']):
            lo,hi=map(float,o['bounds'])
            self.assertTrue(lo<v<hi)
        cert=analyze(example('contrast'))['offsets']['0']
        self.assertGreater(Q(cert['common_factor_fraction_lower']),Q('.11'))
        self.assertEqual(cert['entangled_pair_fraction_lower'],'0')

    def test_chernoff_by_exhaustion(self):
        for lam in [.1,1,4,10,18,30,100]:
            for t in (2,4,7):
                outside=0
                for k in range(300):
                    lo,hi=poisson_window(k,t)
                    if not lo<=lam<=hi:
                        outside += math.exp(k*math.log(lam)-lam-math.lgamma(k+1))
                self.assertLess(outside,2*math.exp(-t))

    def test_trig_and_temperature(self):
        def arctan(x):
            a=sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(31))
            return a-x**63/63,a
        a,b=arctan(Q(1,5))
        c,d=arctan(Q(1,239))
        self.assertTrue(Q('3.141592653589793238')<16*a-4*d<16*b-4*c<Q('3.141592653589793239'))
        for i in range(21):
            t=Q(i,10)
            lo,hi=cos_range(t,t,7)
            self.assertTrue(float(lo)-1e-12<=math.cos(float(7*t)*math.pi)<=float(hi)+1e-12)
            x=thermal_floor(t,Q('1.5'))
            self.assertLessEqual(float(x), math.tanh(float(t)/(.08617333262*3))**2+1e-15)
        self.assertEqual(cos_range(Q(1,5),Q(3,5),5),(-1,1))


class ExactLP(unittest.TestCase):
    def test_profiles(self):
        rng=random.Random(4321)
        for _ in range(50):
            a=[[Q(1),Q(0)],[Q(0),Q(1)]]+[
                [Q(rng.randint(-4,4)) for _ in range(2)] for _ in range(5)]
            b=[Q(2),Q(2)]+[Q(rng.randint(-3,6)) for _ in range(5)]
            c=[Q(rng.randint(-3,4)),Q(rng.randint(-3,4))]
            cert=linear.solve(a,b,c)
            val=linear.verify(a,b,c,cert)
            # Independent vertex enumeration.
            rows=list(zip(a,b))+[([-1,0],Q(0)),([0,-1],Q(0))]
            values=[]
            for ((x,y),u),((s,t),v) in combinations(rows,2):
                det=x*t-y*s
                if det:
                    z=((u*t-y*v)/det,(x*v-s*u)/det)
                    if all(linear.dot(co,z)<=cap for co,cap in rows):
                        values.append(linear.dot(c,z))
            self.assertEqual(val,min(values,default=None))

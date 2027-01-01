"""The false positives found by the independent measurement review."""
from fractions import Fraction as Q
from math import pi, sin, sqrt
import unittest
import numpy as np

from quantum_ruler.spectra import read_json, analyze, verify, response_rows
from quantum_ruler.parity import parity_report
from quantum_ruler.counts import count_report
from tests.test_spectra import example


def short_ring():
    # Two independent isotropic AF rings of four sites. Mix each singlet
    # independently with the maximally mixed state with probability 6%.
    data = example("copper")
    data.update(source='Short-ring control',kind='simulation',cells=[],observations=[])
    data.pop('coherence_cap')
    data.pop('coherence_justification')
    for ch in ('odd','even'):
        for i in range(4):
            x=str(Q(i,2))
            data['cells'].append(dict(id=ch+str(i),channel=ch,q_pi=[x,x],min_abs_E_meV=0))
        data['cells'].append(dict(id=ch+'u',channel=ch,q_pi=[0,2],min_abs_E_meV=0,unseen=True))
    for c in data['cells']:
        if c.get("unseen"):
            continue
        name=c['id']
        y=['3/800','103/2400','77/480','103/2400'][int(name[-1])]
        data['observations'].append(dict(id=name,bounds=[y,y],
            response={q['id']:[int(name==q['id'])]*2 for q in data['cells']}))
    return data


class IndependentChecks(unittest.TestCase):
    def test_size_domain(self):
        data=short_ring()
        y=[Q(o["bounds"][0]) for o in data["observations"][:4]]
        self.assertEqual(sum(y),Q(1,4))
        self.assertEqual(3*(y[0]-y[2]),Q('-.47'))
        self.assertLess(3*(y[0]-y[2]),Q('-.46045'))
        for size in (None,4):
            if size:
                data['periodic_columns']=size
            record=analyze(data)
            self.assertTrue(verify(data,record))
            self.assertEqual(record['shape_by_test_ratio'],{})
            self.assertEqual(record['status'],'unresolved')
        data.update(schema='qr-counts/1',family_risk='0.01')
        for obs in data['observations']:
            y=Q(obs.pop('bounds')[0])
            norm=2400*10**6
            obs.update(foreground=int(y*norm),background=0,background_ratio=[1,1],
                       counts_per_unit=[norm,norm])
        measured=count_report(data)
        self.assertEqual(measured['spectrum_report']['status'],'unresolved')
        self.assertEqual(measured['spectrum_report']['shape_by_test_ratio'],{})

    def test_shifted_dimers(self):
        data=example('interference')
        phase=.423*.009+.293*.04844027304
        self.assertAlmostEqual(phase,2*.009,10)
        self.assertTrue(.0031943<sin(pi*phase)**2<.0031944)
        q=sqrt(.005)
        u=np.sqrt([(1+q)/2,(1-q)/2])
        v=u[::-1]
        # Only product vectors + white noise, so the state is separable.
        a,b=np.kron(u,v),np.kron(v,u)
        rho=(1-1e-12)*(np.outer(a,a)+np.outer(b,b))/2+1e-12*np.eye(4)/4
        p,b=np.linalg.eigh(rho)
        e=-.08617333262*np.log(p)
        high=np.abs(e[:,None]-e[None,:])>.516088
        z=np.diag([.5,-.5])
        for sign,target in [(-1,.25125),(1,.24875)]:
            m=(np.kron(z,np.eye(2))+sign*np.kron(np.eye(2),z))/sqrt(2)
            power=np.abs(b.T@m@b)**2*p
            self.assertAlmostEqual(power[high].sum(),target,10)
            self.assertLess(power[~high].sum(),1.4e-13)
        trap=parity_report(data)
        self.assertEqual(trap['status'],'unresolved')
        parity_report(data,trap)
        data['coherence_cap']=0
        with self.assertRaises(ValueError):
            parity_report(data)
        data['coherence_justification']='Deliberately false for this control.'
        false=parity_report(data)
        self.assertEqual(false['status'],'excluded')
        self.assertEqual(Q(false['contrast_lower']),Q(4329169648717,451641500000000000))

    def test_conic_relaxation(self):
        lo,hi=(Q(1,4),Q(1,8)),(Q(3,4),Q(1,4))
        for gamma in (Q(1),Q(2,5)):
            for lower,upper,_ in response_rows(lo,hi,(True,False),gamma):
                for a in (lo[0],hi[0]):
                    for b in (lo[1],hi[1]):
                        for x,y in ((1,0),(0,1),(1,9),(3,2)):
                            c=2*float(gamma)*sqrt(float(x*y*a*b))
                            mean=float(a*x+b*y)
                            self.assertLessEqual(float(lower[0]*x+lower[1]*y),mean-c+1e-13)
                            self.assertGreaterEqual(float(upper[0]*x+upper[1]*y),mean+c-1e-13)

    def test_one_sided_relative(self):
        sample=example('relative')
        o,e=sample['observations']
        o.update(bounds=[362,None],response={'odd':[1,1],'even':[0,0]})
        e.update(bounds=[0,119],response={'odd':[0,0],'even':[1,1]})
        r=parity_report(sample)
        self.assertEqual(Q(r['contrast_lower']),Q(297074853977,5000000000))
        self.assertEqual(r['status'],'excluded')
        parity_report(sample,r)
        e['bounds']=[0,None]
        r=parity_report(sample)
        self.assertEqual(r['status'],'unresolved')
        self.assertEqual(r['test'],'adverse completion')
        self.assertIsNone(r['contrast_lower'])
        parity_report(sample,r)
        r['certificate']['masses_and_offsets'][0]="0"
        with self.assertRaises(ValueError):
            parity_report(sample,r)

    def test_realizable_ladder(self):
        from tools.control import generate
        data,stats=generate()
        self.assertEqual(data,example('static'))
        leg,cross=([Q(x) for x in stats[k]] for k in
                   ("leg_correlations","cross_leg_correlations"))
        self.assertGreater(min(cross),-Q(1,4))
        # Use an independent complex Fourier transform of the real-space
        # moments, then integrate the nonnegative experimental weight.
        total=signal=0
        for sign in (1,-1):
            coeff=[float(a+sign*b) for a,b in zip(leg,cross)]
            power=np.fft.fft(coeff+[0]+coeff[1:][::-1]).real/3
            self.assertGreater(power.min(),-1e-10)
            q=np.arange(16)*pi/8
            total+=power.mean()
            signal+=np.mean(1.5*(1-np.cos(q)+(1-sign)*10/37)*power)
        self.assertAlmostEqual(total,.5)
        self.assertAlmostEqual(signal,float(Q(stats['weighted_sum'])))
        r=analyze(data)
        self.assertEqual(r['status'],'excluded')
        self.assertTrue(verify(data,r))
        self.assertEqual(r['offsets']['0']['entangled_pair_fraction_lower'],'0')
        shapes=r['shape_by_test_ratio']['20/37']
        self.assertGreater(Q(shapes['rung_fraction_lower']),Q('.0621'))
        self.assertLessEqual(shapes['rectangle_columns'],16)
        self.assertNotIn('32',shapes['window_fractions'])
        del data['periodic_columns']
        self.assertEqual(analyze(data)['status'],'unresolved')

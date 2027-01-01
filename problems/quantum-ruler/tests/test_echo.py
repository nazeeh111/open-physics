"""Independent checks on actual counters, the hidden-state pair and pulse tags."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import unittest

import numpy as np

from quantum_ruler import echo, tags
from quantum_ruler.echo_archive import reconstruct

I=np.eye(2,dtype=complex)
X=np.array([[0,1],[1,0]],complex)
Y=np.array([[0,-1j],[1j,0]],complex)
Z=np.diag([1,-1]).astype(complex)
K=np.kron


def example(name):
    return json.loads((Path("examples")/(name+".json")).read_text())


def draw(rng,n):
    v=rng.normal(size=n)+1j*rng.normal(size=n)
    return v/np.linalg.norm(v)


def random_gate(rng,n):
    return np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))[0]


def echo_signal(v,w,q):
    # From a controlled unitary, evaluate X+iY after the decoder.
    a,b=np.split(v,2)
    return 2*np.vdot(q@a,w@(q@b))


class CounterData(unittest.TestCase):
    def test_counter_aggregate(self):
        x=echo.study()
        self.assertEqual(x["photons"],174549)
        self.assertEqual(x["available_intervals"],2699997)
        self.assertEqual(x["lines"][-1]["exposures"],99997)
        self.assertEqual(x["status"],"unresolved")
        self.assertLess(Q(x["max_standardized_residual_upper"]),Q("1.56"))
        self.assertLess(Q(x["separate_segment_residual_upper"]),Q("1.83"))
        c=x["contrast"]
        self.assertEqual(c["photons"],[7452,5321,21443,17515,5731])
        A=(Q(21443,3)-Q(17515,4)-Q(5731*25000,99997))/2131
        self.assertEqual(Q(c["raw_ratio"]),A)
        e=sum(y*np.log(float(Q(f))) for y,f in zip(c["photons"],c["factors"],strict=True))
        self.assertGreater(e,float(c["log_e_lower"]))
        self.assertGreater(float(c["log_e_lower"]),np.log(1024))

    def test_pinned_data(self):
        if not (Path(".cache/penn")/echo.OBS["readout"]).exists():
            self.skipTest("fetch the raw example to check every acquisition index")
        summary=reconstruct(".cache/penn")
        self.assertEqual(summary["line_labels_checked"],2699997)
        self.assertEqual(sum(sum(i*y for i,y in enumerate(row))
                             for row in summary["photon_histograms"]),174549)
        self.assertEqual(summary,json.loads(Path("reports/acquisition.json").read_text()))

    def test_preserve_mismatch(self):
        from tools.fetch_archive import fetch_echo
        with TemporaryDirectory() as tmp:
            f=Path(tmp)/echo.OBS["readout"]
            f.write_bytes(b"test fixture")
            with self.assertRaises(ValueError):
                reconstruct(tmp)
            with self.assertRaises(ValueError):
                fetch_echo(Path(tmp))
            self.assertEqual(f.read_bytes(),b"test fixture")

    def test_same_detector_curve(self):
        u,v=673/1062,-76/1062
        n=u*X+v*Y+np.sqrt(1-u*u-v*v)*Z
        p=np.linalg.eigh(Y)[1]
        r=np.linalg.eigh(n)[1]
        a,b=[K(p[:,i],r[:,i]) for i in range(2)]
        bell=(a+b)/np.sqrt(2)
        self.assertAlmostEqual(abs(np.linalg.det(bell.reshape(2,2))),.5)
        d=(np.eye(4)-1j*K(Z,X))/np.sqrt(2)
        for j in range(25):
            phi=j*np.pi/4
            R=K(I,np.diag([1,np.exp(1j*phi)]))
            M=R.conj().T@d.conj().T@K(X,I)@d@R
            mixture=(np.vdot(a,M@a)+np.vdot(b,M@b))/2
            self.assertAlmostEqual(mixture,np.vdot(bell,M@bell))
            self.assertAlmostEqual(6498+1062*mixture,
                                   6498-673*np.cos(phi)-76*np.sin(phi))

    def test_arbitrary_controlled_decoder_product_completion(self):
        rng=np.random.default_rng(301)
        for _ in range(12):
            x=draw(rng,4)
            w=random_gate(rng,2)
            phase=np.sqrt(np.linalg.det(w))
            A=phase*np.array([[0,1],[0,0]],complex)
            M=A+A.conj().T
            N=1j*(A-A.conj().T)
            x0=np.vdot(x,K(M,I)@x).real
            y=np.array([np.vdot(x,K(N,q)@x).real for q in (X,Y,Z)])
            e=(I+x0*M+np.linalg.norm(y)*N)/2
            n=(I+sum(q*t for q,t in zip((X,Y,Z),y))/np.linalg.norm(y))/2
            self.assertGreaterEqual(np.linalg.eigvalsh(e)[0],-1e-10)
            for _ in range(8):
                R=random_gate(rng,2)
                U=R.conj().T@w@R
                H=K(np.array([[0,1],[0,0]],complex),U)
                self.assertAlmostEqual(np.trace(K(e,n)@(H+H.conj().T)),
                                       echo_signal(x,w,R).real)

    def test_two_product_witness(self):
        r=echo.echo_report(example("echo"))
        self.assertEqual(r["entangled_weight_lower"],"0.0619026183")
        self.assertEqual(echo.pair_test(Q(1),Q(0))["status"],"unresolved")
        self.assertEqual(echo.pair_test(Q(1),Q(1))["entangled_weight_lower"],"1.0000000000")
        self.assertEqual(echo.pair_test(Q(1),Q(1),Q(1),Q(1))["status"],"unresolved")
        with self.assertRaises(ValueError):
            echo.pair_test(Q(2),Q(0))


class Pulses(unittest.TestCase):
    def test_one_tag_weights(self):
        levels={}
        for code in range(8):
            r=tags.setting(str(code),"+")
            j=r["repeats"][0]
            m={"X":1,"-Y":1j,"-X":-1,"Y":-1j}[r["signed_electron_axis"]]
            levels[j]=levels.get(j,0)+m/8
        self.assertEqual(levels,{0:-.125,1:1j/4,2:.25,3:-1j/4,4:-.125})
        for d in np.linspace(-np.pi,np.pi,45):
            def response(s):
                return sum(c*np.exp(1j*d*(j-2)*s) for j,c in levels.items())
            self.assertAlmostEqual(response(0),0)
            self.assertAlmostEqual(response(1),(np.sin(d)**2+np.sin(d))/2)
            self.assertAlmostEqual(abs(response(1))+abs(response(-1)),abs(np.sin(d)))

    def test_hidden_spins_and_product_cuts(self):
        # Electronic degree of freedom first. Two tagged qubits, then a
        # spectator. The decoder can mix all three non-electron qubits.
        rng=np.random.default_rng(182)
        for blocks in [((0,),(1,),(2,3)),((0,3),(1,2)),((0,1),(2,3)),
                       ((0,2,3),(1,)),((0,),(1,2,3)),((0,1,2),(3,))]:
            groups=sum(any(i<3 for i in block) for block in blocks)
            for _ in range(4):
                v=np.array([1])
                for block in blocks:
                    v=K(v,draw(rng,2**len(block)))
                p=np.argsort(sum(blocks,()))
                v=v.reshape([2]*4).transpose(p).ravel()
                w=random_gate(rng,8)
                a,b=rng.uniform(0,2*np.pi,2)
                mean=0j
                for i,j in product(range(8),repeat=2):
                    setting=tags.setting(str(i)+str(j),"+-")
                    x,y=setting["repeats"]
                    phase=tags.ANALYZERS.index(setting["signed_electron_axis"])
                    R=K(K(np.diag([1,np.exp(1j*a*x)]),np.diag([1,np.exp(1j*b*y)])),I)
                    mean+=1j**phase*echo_signal(v,w,R)/64
                self.assertLessEqual(abs(mean),2**(1-groups)+1e-12)

    def test_sharp_partition_caps_and_wrong_tag(self):
        # In each component prepare an equal cat on its named sites. An
        # isolated single spin is |+>. Decoder flips every tagged bit.
        for parts in ((1,1,1),(1,2),(2,1),(3,)):
            v=np.ones(1)
            for n in parts:
                vec=np.zeros(2**n)
                vec[0]=vec[-1]=2**-.5
                v=K(v,vec)
            mean=0j
            for a,b in product(range(8),repeat=2):
                d=tags.setting(str(a)+str(b),"++")
                x,y=d["repeats"]
                R=K(np.diag([1,1j**x]),np.diag([1,1j**y]))
                mean+=1j**tags.ANALYZERS.index(d["signed_electron_axis"])*echo_signal(v,K(X,X),R)/64
            self.assertAlmostEqual(abs(mean),2**(1-len(parts)))
        # Electron and spectator are a Bell pair, named nucleus is fixed
        # in zero. If pulses hit the spectator this false assignment scores 1.
        v=(np.eye(8)[0]+np.eye(8)[5])/np.sqrt(2)
        for wrong in [True,False]:
            mean=0j
            for a in range(8):
                d=tags.setting(str(a),"+")
                U=np.diag([1,1j**d["repeats"][0]])
                R=K(I,U) if wrong else K(U,I)
                mean+=1j**tags.ANALYZERS.index(d["signed_electron_axis"])*echo_signal(v,K(I,X),R)/8
            self.assertAlmostEqual(abs(mean),int(wrong))

    def test_coherent_pulse_error(self):
        data=example("long-echo")
        r=np.hypot(673,76)
        state=K((I-r/1062*X)/2,(I+(673*X-76*Y)/r)/2)
        U=K(I,np.diag([np.exp(-1j*np.pi/16),np.exp(1j*np.pi/16)]))
        V=(np.cos(.015)*np.eye(4)+1j*np.sin(.015)*K(Y,Z))@U
        for j in range(49):
            v=np.linalg.matrix_power(V,j)
            out=v@state@v.conj().T
            mx=np.trace(K(X,X)@out).real
            my=np.trace(K(Y,X)@out).real
            phi=np.pi*j/8
            self.assertAlmostEqual(mx,-(673*np.cos(phi)+76*np.sin(phi))/1062)
            self.assertAlmostEqual(my,(673*np.sin(phi)-76*np.cos(phi))*np.sin(.03*j)/r)
            for key,value in [("X"+str(j),mx),("Y"+str(j),my)]:
                if key in data["observations"]:
                    a,b=map(float,data["observations"][key])
                    self.assertTrue(a<=value<=b)
        result=tags.tag_report(data)
        self.assertEqual(result["all_joined"],"unresolved")
        self.assertEqual(Q(result["bias_upper"]),Q(".72"))
        low=Q(result["detail"]["even"][0])-Q(result["detail"]["odd"][1])
        self.assertGreater(low,1+8*Q(".015"))
        del data["per_repeat_errors"]
        with self.assertRaises(ValueError):
            tags.tag_report(data)
        short=example("five")
        short["per_repeat_errors"]=["0.01"]
        self.assertEqual(Q(tags.tag_report(short)["bias_upper"]),Q(".07"))

    def test_reports(self):
        r=tags.tag_report(example("five"))
        self.assertEqual(r["all_joined_weight_lower"],"0.0700000000")
        r=tags.tag_report(example("tags"))
        self.assertEqual(r["all_joined_weight_lower"],"0.3896514574")
        self.assertEqual(tags.projected(Q(1,2),3)["all_joined"],"unresolved")
        self.assertEqual(tags.projected(Q(1,4),4)["sites_in_one_factor_lower"],2)
        for x in ("","8","3C"):
            with self.assertRaises(ValueError):
                tags.setting(x,"+")
        for change in ({"positive":True},{"trials":1},{"risk":"0"},{"phase":4},{"signs":"+"}):
            d=example("tags")
            d["observations"].update(change)
            with self.assertRaises(ValueError):
                tags.tag_report(d)
        d=example("five")
        d["observations"]["Y1"]=[-2,1]
        with self.assertRaises(ValueError):
            tags.tag_report(d)

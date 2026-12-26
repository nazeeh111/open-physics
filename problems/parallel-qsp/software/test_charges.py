import copy
import unittest
from unittest.mock import patch
from fractions import Fraction as Q
from pathlib import Path

from charges import at_left, depths, halve
from coupled import certificate
from coupled_check import check
from extended_basis import target
from gate_batch import compose
from sine_gap import contrast, sine15
from two_mix import capped, unrestricted, WEIGHTS
from verify import read

ROOT = Path(__file__).resolve().parent.parent


class QueryCost(unittest.TestCase):
    def test_charge_comes_from_actual_root_symmetry(self):
        for case, values in [(("gauss",14,2,3),[14,14]),
                             (("cos",28,2,7),[14,14]),
                             (("sin",15,2,4),[7,8]),
                             (("entropy",28,2,0),[28,28])]:
            name="-".join(map(str,case))
            doc=read(ROOT/"joins"/(name+".json"))
            p,_=target(case)
            self.assertEqual(depths(p,doc["core"]),values)

    def test_composition_and_opposite_endpoint(self):
        case=("entropy",28,2,0)
        p,_=target(case)
        q=halve(p)
        a=compose([[x,0] for x in q])
        self.assertEqual([Q(x) for x,y in a],p)
        self.assertTrue(all(Q(y)==0 for x,y in a))
        with self.assertRaises(ValueError):
            halve([0,1])
        B=2**128
        self.assertTrue(at_left(B,[(B,0)],[0]))
        self.assertFalse(at_left(B,[(-B,0)],[0]))

    def test_degree_mutation(self):
        case=("sin",15,2,4)
        p,bias=target(case)
        with patch("extended_basis.instance",return_value=(p+[Q(0),Q(1)],bias)):
            with self.assertRaisesRegex(ValueError,"target degree"):
                target(case)

    def test_different_gate_allocation(self):
        from gate_batch import test as replay
        case=("sin",15,2,4)
        path=ROOT/"joins"
        changed=read(path/"responses"/"sin-15-2-4.json")
        changed["depth"]+=1
        with patch("gate_batch.response",return_value=changed):
            with self.assertRaisesRegex(ValueError,"stored response"):
                replay(case,path)

    def test_target(self):
        p,_=target(("sin",15,2,4))
        self.assertEqual(p,sine15())
        self.assertEqual(contrast(p),Q(611961845997088144,407698691540765625))


class CoupledModels(unittest.TestCase):
    def test_both_charges(self):
        self.assertEqual(capped(),Q(1493,1250))
        self.assertGreater(unrestricted(),Q("3.00509"))
        with self.assertRaises(ArithmeticError):
            unrestricted(WEIGHTS[:-1]+(1,))

    def test_relaxation_on_a_known_word(self):
        # x R is one depth-one parallel atom. Serial T_1 is also allowed.
        p=[Q(0),Q(0),Q(1)]
        for weighted in (True,False):
            witness=certificate(p,1,weighted)
            report=check(p,1,weighted,witness)
            lo,hi=report["bounds"]
            self.assertLessEqual(report["full_lower"],lo)
            self.assertLessEqual(lo,2 if weighted else 1)
            self.assertGreaterEqual(hi,2 if weighted else 1)
            self.assertEqual(report["orders"],1)

    def test_reject_edited_dual_and_order(self):
        p,_=target(("sin",15,2,4))
        w=read(ROOT/"joins"/"coupled"/"sin-15-2-4.json")["A"]
        res=check(p,8,False,w)
        self.assertGreater(res["bounds"][0],Q("1.5079"))
        self.assertLess(res["bounds"][1],Q("1.508"))
        for mutate in [
               lambda a:a["dual"].__setitem__(0,"3"),
               lambda a:a["dual"].__setitem__(0,True),
               lambda a:a["interpolation"].__setitem__("1",[[True,True]]),
               lambda a:a["support"][0].__setitem__(2,True),
               lambda a:a["support"][0].__setitem__(2,"0"),
               lambda a:a["support"].append(["serial",[9],"1"]),
               lambda a:a["support"].append(["serial",[2],"1"]),
               lambda a:a["support"].append(["parallel",[9],"1"]),
               lambda a:a["interpolation"].pop("7"),
               lambda a:a["interpolation"].__setitem__("5",[["1","0"]]),
               lambda a:a["interpolation"].__setitem__("3",[["-1","1"]]),
               lambda a:a.update(weighted=True)]:
            data=copy.deepcopy(w)
            mutate(data)
            with self.assertRaises(ValueError):
                check(p,8,False,data)


if __name__=="__main__":
    unittest.main()

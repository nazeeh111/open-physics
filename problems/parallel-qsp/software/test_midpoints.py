"""Short regression checks. Run from software with python3 -BSO test_midpoints.py."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase, main
from math import prod
from fractions import Fraction
import csv
import json

import profile_samples as producer
import profile_verify as checker


DATA = Path(__file__).resolve().parents[1]/"limits"


class Midpoints(TestCase):
    def setUp(self):
        temp=TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.out=Path(temp.name)
        self.f=self.out/"window-8-1-2.json"
        self.original=(DATA/self.f.name).read_bytes()
        self.f.write_bytes(self.original)
        with (DATA/"limits.csv").open(encoding="ascii",newline="") as stream:
            self.row=next(r for r in csv.DictReader(stream)
                          if (r["p"],r["parity"],r["spread"])==("8","1","2"))

    def test_independent(self):
        self.assertEqual(checker.case(self.out,self.row),(8,1,2))
        self.assertEqual(self.row,{k:str(v) for k,v in producer.verify(producer.read(self.f)).items()})

    def test_parities_and_spreads(self):
        for bit in [0,1]:
            for spread in range(5):
                doc=producer.example(8,bit,spread)
                result=producer.verify(doc)
                m=doc["denominator"]
                q=doc["left_count"]
                row=[Fraction(doc["first_numerator"]+doc["step"]*j,m) for j in range(q)]
                squared=prod(row)**2/(256+bit)
                self.assertLessEqual(Fraction(result["normalized_lo"])**2,squared)
                self.assertLessEqual(squared,Fraction(result["normalized_hi"])**2)

    def test_tree(self):
        for size in range(1,32):
            a=list(range(7,7+size))
            p,t=producer.pair_product(a,11)
            self.assertEqual(p,prod(a))
            self.assertEqual(Fraction(t,p),sum(Fraction(11,j) for j in a))

    def test_ticks(self):
        self.assertEqual(producer.bracket(3,1,9),("1.0000000000",)*2)
        self.assertEqual(producer.bracket(12,5,5,1),("1.0","1.1"))
        self.assertEqual(producer.bracket(7,5,2,1),("0.9","1.0"))

    def test_input_damage(self):
        for key in json.loads(self.original):
            doc=json.loads(self.original)
            doc[key]+=1
            self.f.write_text(json.dumps(doc))
            with self.assertRaises(ValueError):
                checker.case(self.out,self.row)
            with self.assertRaises(ValueError):
                producer.verify(producer.read(self.f))

    def test_type_damage(self):
        for altered in [self.original.replace(b'"parity":1',b'"parity":true'),
                        self.original.replace(b'"parity":1',b'"parity":1.0'),
                        b'{"power":8,'+self.original[1:],b'{}',b'[]']:
            self.f.write_bytes(altered)
            with self.assertRaises(ValueError):
                checker.case(self.out,self.row)
            with self.assertRaises(ValueError):
                producer.verify(producer.read(self.f))

    def test_output_damage(self):
        for key,bad in [("n","256"),("support","2"),("normalized_lo","1.0000000000"),
                        ("normalized_hi","1.4000000000"),("normalized_lo","0.15"),
                        ("normalized_lo","0.0000000001")]:
            with self.assertRaises(ValueError):
                checker.case(self.out,dict(self.row,**{key:bad}))
        with self.assertRaisesRegex(ValueError,"normalized squared cost"):
            checker.case(self.out,dict(self.row,normalized_lo="1.0000000000",normalized_hi="1.0000000001"))

    def test_no_overwrite(self):
        f=self.out/"window-8-0-0.json"
        f.write_bytes(b'{"power":8}')
        with self.assertRaises(ValueError):
            producer.run(self.out,True)
        self.assertEqual(f.read_bytes(),b'{"power":8}')

    def test_bad_table(self):
        table=(DATA/"limits.csv").read_text()
        for data in [table.replace("p,parity","p,p,parity"),table.replace("8,0,0,256","8,0,0,1,256"),
                     "\n".join(table.splitlines()[:8])]:
            (self.out/"limits.csv").write_text(data)
            with self.assertRaises(ValueError):
                checker.suite(self.out)


if __name__=="__main__":
    main()

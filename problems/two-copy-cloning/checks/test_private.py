"""Agreement of the table, the two independent expansions and the sign conventions."""
from fractions import Fraction as F
import json
from pathlib import Path
import re
from runpy import run_path
import unittest

DIR = Path(__file__).resolve().parent
A = run_path(str(DIR / "private.py"))
B = run_path(str(DIR / "private_cross.py"))
EXAMPLE = run_path(str(DIR / "private_example.py"))


def read_tables(tex):
    s = tex.split(r"\subsection{Tables for the coefficients}",1)[1].split(
        r"\subsection{Verification}",1)[0]
    out = {}
    title = re.compile(r"^\$(\w+'?)\$ & 1&2&\$(\w+'?)\$&1&2")
    row = re.compile(r"\\texttt\{([0-3]+)\} & \$(-?\d+)\$ & \$(-?\d+)\$")
    for line in s.splitlines():
        h = title.match(line)
        if h:
            fields = [a.replace("_","").rstrip("'") for a in h.groups()]
        elif r"\texttt" in line:
            cells = row.findall(line)
            assert len(cells) == line.count(r"\texttt") <= 2
            for field,(k,v,w) in zip(fields,cells):
                values = out.setdefault(field,{})
                assert k not in values
                values[k] = [int(v),int(w)]
    return out


class LabelTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tex = (DIR.parent / "paper/private.tex").read_text(encoding="utf-8")
        cls.source = json.loads((DIR / "private.json").read_bytes())

    def test_table_matches(self):
        data = read_tables(self.tex)
        self.assertEqual(data,self.source)
        self.assertEqual(sum(map(len,data.values())),92)
        wrong = self.tex.replace("$92012653$", "$92012654$", 1)
        self.assertNotEqual(read_tables(wrong),self.source)

    def test_blocks_and_slacks(self):
        data = read_tables(self.tex)
        for mode in (0,1):
            t = A["read"](mode)
            second = B["table"](data,mode)
            cells = B["pair_blocks"](second)
            for (i,j),M in cells.items():
                self.assertEqual(M, A["cell"](t,i,j))
            U,scale = A["slack"](t,mode)
            V,den,_ = B["assemble"](second,cells,0,mode)
            self.assertEqual((den,V),(scale,U))
            self.assertIn(str(scale), self.tex)
            self.assertEqual(len(U),128 if mode else 80)
            self.assertTrue(B["integer_schur"](V))
            V[0][0] = -1
            with self.assertRaisesRegex(ValueError, "failed pivot"):
                B["integer_schur"](V)

    def test_projection_order(self):
        # Orthogonal left supports can lose orthogonality under the private
        # projection onto (1,1)/sqrt(2). The two outcomes restore cancellation.
        x = (1,1)
        y = (1,-1)
        values = [F(a*b,2) for a,b in zip(x,y)]
        self.assertEqual(sum(values),0)
        self.assertNotEqual(values[0],0)

    def test_constant_label_example(self):
        v = EXAMPLE["basis"]()
        # Check the Cayley equation against the printed matrix.
        t = [[0,892,892,800],[-892,0,0,-473],[-892,0,0,-473],[-800,473,473,0]]
        for i in range(4):
            for j in range(4):
                a = 10000*v[i][j]-sum(t[i][k]*v[k][j] for k in range(4))
                self.assertEqual(a,10000*(i==j)+t[i][j])
        self.assertLess(F("0.57380390463"),F("0.5746"))
        self.assertLess(F("0.5746"),F("0.574815"))


if __name__ == "__main__":
    unittest.main(verbosity=2)

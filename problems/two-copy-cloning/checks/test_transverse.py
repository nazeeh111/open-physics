"""Regression tests for the integer witnesses and their presentation."""
import json
from pathlib import Path
import re
from runpy import run_path
import unittest

HERE = Path(__file__).resolve().parent
V = run_path(str(HERE/'transverse.py'))
W = run_path(str(HERE/'transverse_cross.py'))
params = json.loads((HERE/'transverse.json').read_bytes())


class Transverse(unittest.TestCase):
    def test_printed_table(self):
        src = (HERE.parent/'paper/twolabels.tex').read_text()
        table = src.split(r'\label{tab:wit}')[1].split(r'\bottomrule')[0]
        rows = [p.split('&')[1:] for p in table.splitlines() if p.startswith('$')]
        self.assertEqual(len(rows),13)
        for col,name in enumerate(['mid','edge','cut']):
            vals = [int(x) for row in rows for x in re.findall(r'-?\d+',row[col])]
            self.assertEqual(vals,params[name])

    def test_blocks(self):
        for p in params.values():
            data = V['decode'](p)
            k,m,h = W['decode'](p)
            self.assertEqual(k,data[0])
            for i in range(16):
                for j in range(16):
                    self.assertEqual(V['entry'](data,i//4,j//4,i%4,j%4),(m[i][j],h[i][j]))

    def test_global_rejection(self):
        p = params['cut'][:]
        p[29] = -p[29]
        t,l,s = V['CASES']['cut']
        a = V['large'](V['decode'](p),t,l,s)
        self.assertLess(V['definite'](a),64)
        _,m,h = W['decode'](p)
        with self.assertRaisesRegex(ValueError,'failed pivot'):
            W['global_check'](m,h,t,l,s)

    def test_coarse_interval_rejection(self):
        p = params['cut']
        data = V['decode'](p)
        self.assertIsNotNone(V['verify'](data,'cut',16))
        r,m,_ = W['decode'](p)
        with self.assertRaisesRegex(ValueError,'failed pivot'):
            W['local_check'](m,r,20,16)

    def test_missing_term_rejection(self):
        p = params['edge'][:]
        p[0] = 0
        self.assertIsNotNone(V['verify'](V['decode'](p),'edge',16))
        r,m,_ = W['decode'](p)
        with self.assertRaisesRegex(ValueError,'failed pivot'):
            W['local_check'](m,r,60,16)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Run without -O")
    unittest.main(verbosity=2)

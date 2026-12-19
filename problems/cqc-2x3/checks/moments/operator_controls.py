"""In-memory negative controls for the separate verifier."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import operator_verify as v


def expect_error(name, f):
    try:
        f()
    except ValueError as exc:
        print(name, 'correctly rejected:', exc, flush=True)
        return
    raise RuntimeError(name + ' was unexpectedly accepted')


data = v.load()
goals = v.targets()
groups, relations = v.coordinates(), v.rules()
d, coeff = v.gram(data['10'], groups)
v.verify(goals[1, 0], d, coeff, relations)
expect_error('unreflected reversed order', lambda: v.verify(goals[0, 1], d, coeff, relations))
extra_gap = v.N * (v.Z*v.Z*v.avg(v.A @ v.A) + v.X*v.X*v.avg(v.B @ v.B))*v.F(1, 10000000)
expect_error('gap enlarged by 1e-7',
             lambda: v.verify(goals[1, 0] - extra_gap, d, coeff, relations))
data['10'][0][1][0] += 1
d, coeff = v.gram(data['10'], groups)
expect_error('one numerator unit', lambda: v.verify(goals[1, 0], d, coeff, relations))
data['10'][0][1][0] = -1
expect_error('negative diagonal', lambda: v.positive_rank(data['10'][0][1:]))
expect_error('zero diagonal with a nonzero row', lambda: v.positive_rank([[0, 1], [1]]))
expect_error('indefinite with positive diagonal', lambda: v.positive_rank([[1, 2], [1]]))
v.check(v.positive_rank([[1, 2], [4]]) == 1, 'rank-one control')
print('rank-one positive control accepted')

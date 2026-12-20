"""A four-qubit output cannot be constant on a logical two-plane."""
from collections import Counter
from itertools import product
import json
from pathlib import Path

from stars import add_equation, add_test, key, splitrow, words
from three import check

NS = (3,4)
ZERO = {(1,0),(2,0),(1,1)}
UNIT = key(((0,)*3,(0,)*4))


def vanishes(digits):
    check(len(digits)==7 and all(t in range(5) for t in digits),'zero word')
    # The three slots respectively omit patterns 3, 2 and 1.
    for j in (3,2,1):
        a = sum(t not in (0,j) for t in digits[:3])
        b = sum(t not in (0,j) for t in digits[3:])
        if (a,b) in ZERO:
            return True
    return False


def verify(data):
    check(tuple(data['split'])==NS and data['pure'] is False,'hiding hypotheses')
    den = int(data['den'])
    check(den>0,'hiding denominator')
    row = Counter()
    for i,j,c in [(3,0,-2)]+[(0,j,1) for j in range(1,5)]:
        for k,v in splitrow(NS,'A',(i,j)).items():
            row[k] += c*den*v
    for label,z,m in data['tests']:
        add_test(row,NS,label,z,int(m))
    for label,m in data['eq']:
        if label.startswith('z'):
            digits = tuple(map(int,label[1:]))
            check(vanishes(digits),'unsupported vanishing moment')
            row[key((digits[:3],digits[3:]))] += int(m)
        else:
            add_equation(row,NS,label,int(m),False)
    valid = {key(w) for w in product(words(3),words(4))}-{None}
    row.pop(None,None)
    check(set(row)<=valid and len(valid)==310,'hiding variables')
    upper = row[UNIT]+sum(abs(row[q]) for q in valid-{UNIT})
    print('310 variables,',len(data['tests']),'tests,',len(data['eq']),
          'equations, upper',upper,'/',den,flush=True)
    check(1000*upper<986*den,'hiding sign')
    return upper,den


if __name__=='__main__':
    verify(json.loads(Path(__file__).with_suffix('.json').read_text()))

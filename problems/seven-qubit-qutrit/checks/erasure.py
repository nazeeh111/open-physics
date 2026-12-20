"""Upper certificate for the number of erasures that can weaken weight-four tomography."""
from collections import Counter
from itertools import product
import json
from pathlib import Path

from stars import add_equation, add_test, key, splitrow, words
from three import check

NS = (1,6)
DEN = 10**54


def verify(data):
    row = Counter()
    # The S rows already contain the factor 128.
    for support,mult in [((0,0),12),((1,0),12),((0,1),3),((1,1),3)]:
        for label,c in splitrow(NS,'S',support).items():
            row[label] += c*mult*(DEN//256)
    for label,c in splitrow(NS,'A',(1,0)).items():
        row[label] -= 4*DEN*c
    for lab,w,t in data['tests']:
        check(type(t) is int,'test multiplier')
        add_test(row,NS,lab,w,t)
    for name,t in data['eq']:
        check(type(t) is int,'equation multiplier')
        add_equation(row,NS,name,t,False)
    valid = {key(z) for z in product(*(words(n) for n in NS))}-{None}
    row.pop(None,None)
    check(len(valid)==144 and set(row)<=valid,'coordinate set')
    one = key(((0,),(0,)*6))
    value = row[one]+sum(abs(row[h]) for h in valid-{one})
    check(10**6*value < 3928458*DEN,'incident erasure upper bound')
    return value


def main():
    data = json.loads(Path(__file__).with_name('erasure.json').read_text())
    value = verify(data)
    print('Weight-four readout on five sites,',len(data['tests']),'tests,',
          len(data['eq']),'equations. Upper',value,'/',DEN,flush=True)


if __name__=='__main__':
    main()

"""Upper bounds on the total Pauli response in a logical qubit."""
from collections import Counter
import json
from pathlib import Path

from fourleak import COLORS, NS, ONE, equation, label, positive, product, scalar, words
from three import check


def verify(data):
    check(data['pure'] is False and tuple(data['split']) == NS, 'plane hypotheses')
    d = int(data['den'])
    check(d > 0 and d%128 == 0, 'scale')
    row = Counter()
    # The scalar D rules are scaled by 128.
    scalar(row, ('D','00',3,0), d//128)
    for lab,z,w in data['tests']:
        positive(row, lab, z, int(w))
    for name,w in data['eq']:
        equation(row, name, int(w))
    keys = {label(c,(u,v)) for c,u,v in product(COLORS,words(3),words(4))}
    check(set(row) <= keys and len(keys-{None}) == 1645, 'plane moments')
    rest = sum(abs(w) for k,w in row.items() if k not in (ONE,None))
    upper = row[ONE]+rest
    print('1645 variables,',len(data['tests']),'tests,',len(data['eq']),
          'equations. Upper',upper,'/',d,flush=True)
    check(100*upper < 245*d, 'transmission sign')
    return upper,d


if __name__ == '__main__':
    verify(json.loads(Path(__file__).with_suffix('.json').read_text()))

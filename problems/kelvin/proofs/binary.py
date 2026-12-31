"""Exhaustive integer check on every edge of the fitted binary model."""
from pathlib import Path
import json
def verify(obj):
    p=obj['p'];cost=obj['cost'];rate=obj['rate']
    assert obj['scale']==10**9 and type(rate) is int and rate>0
    assert cost['00000']==0 and all(type(t) is int for t in [*p.values(),*cost.values()])
    missed=0
    for i in range(32):
        w=format(i,'05b')
        price=cost[min(w,w[::-1])]
        charge=rate*(i>>4)
        missed+=int(price<charge)
        assert price+p[w[:4]]-p[w[1:]]>=charge
    print('32 binary edges,',missed,'need a transfer. Fitted cost per missing site >=',rate,'billionths')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    verify(json.loads(Path(__file__).with_suffix('.json').read_text()))

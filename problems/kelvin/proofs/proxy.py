"""Check only an integer finite-range energy. This is not a foam area verifier."""
import json, itertools
from pathlib import Path
def check(a):
    assert a['scale']==10**9 and type(a['lambda']) is int and a['lambda']>0
    c,p,m=a['cost'],a['p'],a['lambda']
    assert all(type(i) is int for i in [*p.values(),*c.values()]) and c['SSS']==0
    edges=0;raw=0
    for tpl in itertools.product('STst',repeat=3):
        word=''.join(tpl)
        rep=min(word,word.swapcase(),word[::-1],word[::-1].swapcase())
        wt=c[rep]
        l=int(tpl[0] in 'Tt')+int((tpl[0] in 'ST')!=(tpl[1] in 'ST'))
        if wt<m*l:raw+=1
        assert wt+p[word[:2]]-p[word[1:]]>=m*l
        edges+=1
    print(edges,'directed triples /',raw,'require redistribution / per defect at least',m,'in units of 1e-9')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    check(json.loads(Path(__file__).with_name('proxy.json').read_text()))

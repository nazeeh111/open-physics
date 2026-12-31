"""Numerical displacement fields for a small window on an extremely long wave."""
from prepare import *
f,state,pres=load(2,1)
H=assemble(f,state,pres)
q=waves(f,H,[200,512,2000])
for e in q:
    q2=(2/e['period'])**2
    assert 1.194<e['value']/q2<1.196
Path('visual/long.json').write_text(json.dumps(q,separators=(',',':')))

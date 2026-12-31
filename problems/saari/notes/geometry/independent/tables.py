import json
from pathlib import Path
from math import lcm,comb
P=1000003
f=json.loads(Path('polys.json').read_text())
bases=([0,1],[-1,1],[-1,4],[-3,4],[1,-3,3],[-18,91,-139,67])
def emit(p): print(len(p),*(x%P for x in p))
def table(a):
    print(len(a))
    for p in a:emit(p)
for k in ('E','N','h','M2'):table(f[k])
for p in bases:emit(p)
for d,r,a in zip([46,7,7,14],[85,20,20,80],f['small']):
    print(d,r)
    table(a)
for k in ('G','L'): table(f[k])
emit(f['full']);emit(f['res'])
for m,b,k,c,bad in f['bases']:
    print(m,k)
    emit(b)

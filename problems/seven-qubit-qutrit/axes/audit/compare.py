"""Compare the two expansions coordinate by coordinate."""
from pathlib import Path
import sys
import hashlib
import json

here=Path(__file__).resolve().parent
root=here.parent/'checks'
sys.path.insert(0,str(root))
sys.path.insert(0,str(here))
import axes
import words

def verify(label,sign):
    buf=(root/(label+'.json')).read_bytes()
    print(label,hashlib.sha256(buf).hexdigest(),flush=True)
    d=json.loads(buf)
    first={}
    axes.verify(d,sign,lambda r:first.update((bytes(k),v)for k,v in r.items()))
    second={}
    words.run(d,sign,second.update)
    keys=sorted(set(first)|set(second))
    if len(keys)!=1133:raise ValueError('coordinate count')
    h=hashlib.sha256()
    for k in keys:
        x=first.get(k,0)
        if x!=second.get(k,0):raise ValueError(('coordinate',k))
        h.update(k+str(x).encode()+b'\n')
    print('All',len(keys),'coefficients agree',h.hexdigest(),flush=True)

if __name__=='__main__':
    for a,b in [('axes',0),('minus',-1),('plus',1),('mixed',-2)]:verify(a,b)

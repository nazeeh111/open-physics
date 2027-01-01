"""Cardinality proof for small integer coordinates, using only the standard library."""
from itertools import product
from pathlib import Path
import lzma,sys
from shellhost import core,normalize
from check_five import cnf,verify
if not __debug__:raise SystemExit("Enable assertions.")
def one(h):
    V=sorted({normalize(t) for t in product(range(-h,h+1),repeat=3) if any(t)})
    n=len(V)
    W,E,T=core(V)
    assert (n,len(W),len(E),len(T))=={3:(145,97,282,50),4:(289,205,762,110)}[h]
    def keys(rows):
        return [tuple(v+1 for v in r) for r in sorted(rows,key=lambda r:r[::-1])]
    base=Path('cert/height')
    markings=(base/f'h{h}.txt').read_text().splitlines()
    k,F=cnf(len(W),keys(E),keys(T),markings)
    if '--compare' in sys.argv:
        rows=Path(f'scratch/h{h}extended.cnf').read_text().splitlines()
        assert rows[0]==f'p cnf {k} {len(F)}'
        assert [list(map(int,v.split())) for v in rows[1:]]==[v+[0] for v in F]
    print('Height',h,n,'directions',len(W),'eligible',len(E),'orthogonal pairs',len(T),'bases',len(markings),'markings',k,'variables',len(F),'clauses',flush=True)
    with lzma.open(base/f'h{h}.rup.xz','rb') as f:steps=verify(k,F,f)
    print("Verified",steps,"steps by reverse unit propagation to the empty clause.")
if __name__=='__main__':
    heights=[int(v) for v in sys.argv[1:] if v!='--compare']
    for h in heights or [3]:one(h)

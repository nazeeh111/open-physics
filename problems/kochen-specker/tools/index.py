"""Create the fixed binary file inventory. Repeating this command checks it."""
from pathlib import Path
import sys,hashlib
if not __debug__:raise SystemExit('Use Python without -O')
def inventory(n):
    root=Path(f'scratch/basis{n}')
    out=Path(f'cert/basis{n}.sha256')
    data=[];files=set()
    for line in Path(f'results/store{n}.txt').read_text().splitlines():
        tag,v,t,c=line.split()
        assert tag=='C' and 3<=int(v)<=n and 1<=int(t)<int(v)
        f=root/f'b{v}_{t}.bin'
        assert 1<=int(c)<=62_000_000 and f.stat().st_size==2*int(t)*int(c)
        assert f not in files;files.add(f)
        h=hashlib.sha256()
        with f.open('rb') as r:
            while s:=r.read(1<<20):h.update(s)
        data.append(' '.join([v,t,c,h.hexdigest()]))
    assert set(root.glob('*.bin'))==files and data
    packed=(''.join(x+'\n' for x in data)).encode()
    if out.exists():assert out.read_bytes()==packed
    else:
        with out.open('xb') as dest:dest.write(packed)
    print(out,len(files),hashlib.sha256(packed).hexdigest(),flush=True)
if __name__=='__main__':
    for n in sys.argv[1:]:inventory(int(n))

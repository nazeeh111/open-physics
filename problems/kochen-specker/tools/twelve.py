"""Read the order-26, twelve-basis reservation trees and bind each deferred root."""
from collections import Counter
from pathlib import Path
import argparse
import json
import re
import subprocess
import replay

if not __debug__:
    raise SystemExit("Keep assertions on.")
base=Path("cert/twelve")
receipts=Path("results/checked/twelve")
total=7962


def files(i):
    prefix=base/('main' if not i else f"r{i}")
    return [prefix.with_suffix(x) for x in ('.gz','.txt','.jsonl.xz')]


def check(i,prior=False):
    assert 0<=i<=total
    proof,text,geom=files(i)
    exe=Path("scratch/strong12reader" if i else "scratch/r12reader")
    key=receipts/f'{i}.json'
    paths=[proof,text,exe,replay.Inventory,Path('tools/reserve.cpp'),Path('tools/cover.cpp'),Path('tools/bind.hpp')]
    if geom.exists():
        paths.append(geom)
    def identity():
        return {str(p):replay.digest(p) for p in paths}
    before=identity()
    rows=text.read_bytes()
    if prior:
        receipt=json.loads(key.read_text())
        assert receipt['hashes']==before
        log=receipt['log']
    else:
        v=subprocess.run([exe,str(i-1 if i else 0),str(total if i else 1),proof,
                          replay.Directory,replay.Inventory],capture_output=True)
        assert v.returncode in (0,2),v.stderr[-420:]
        assert v.stdout==rows
        log=v.stderr.decode('ascii')
    lines=log.splitlines()
    assert len(lines)==2 and lines[0]=='Basis inventory '+replay.InventoryHash
    matched=re.fullmatch(r'Twelve (\d+) checked (\d+) words (\d+) signs (\d+) frames (\d+) emitted (\d+) missing',lines[1])
    assert matched
    roots,words,signs,frames,emitted,missing=map(int,matched.groups())
    assert roots==(1 if i else total) and words>=roots and signs+frames+emitted+missing<=words
    if not prior:
        assert v.returncode==2*bool(missing)
    pending=set()
    out=[]
    for row in rows.splitlines(keepends=True):
        mark,n,t,idx,*L=row.split()
        idx=int(idx)
        assert n==b'26' and t==b'12' and 1<=idx<=total and (not i or i==idx)
        if mark==b'H':
            assert i==0 and idx not in pending and len(L)==12
            pending.add(idx)
        else:
            assert mark==b'C' and len(L)==26
            out.append(row)
    assert (len(pending),len(out))==(missing,emitted)
    stat=replay.euler(replay.inventory(),26)
    assert stat[26,12]==total
    job=replay.Job(26,f'12-{i}',12,12,i-1 if i else 0,total if i else 1,True)
    closed=replay.obligations(job,b''.join(out),geom,stat)
    assert sum(closed.values())==emitted
    data=dict(hashes=before,log=log,closed=dict(closed))
    if prior:
        assert data==receipt
    else:
        assert identity()==before
        receipts.mkdir(parents=True,exist_ok=True)
        key.write_text(json.dumps(data,sort_keys=True)+'\n')
    return pending,Counter(words=words,signs=signs,frames=frames,geometry=emitted)


def verify(prior=False):
    pending,s=check(0,prior)
    print('Base tree',total,'roots',dict(s),'to recheck',len(pending),flush=True)
    for k,i in enumerate(sorted(pending),1):
        left,z=check(i,prior)
        assert not left
        s.update(z)
        if k%100==0:
            print('Audited',k,'of',len(pending),dict(s),flush=True)
    print('Covered',total,'order-26 roots with twelve bases.',dict(s))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--receipts',action='store_true')
    args=parser.parse_args()
    verify(args.receipts)

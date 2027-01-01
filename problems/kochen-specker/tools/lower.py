"""Full T>=11 coverage through order 25. Requires the geometric lemmas.

Fresh mode reruns the mass test and every trace and SAT proof.
--receipts checks the current files against the trusted local replay records.
It still reconstructs the deferred roots and verifies all algebraic leaves.
"""
import argparse, gzip, json
from collections import Counter
from pathlib import Path
import cubes, replay
if not __debug__:raise SystemExit("Assertions required")

def sparse25(receipts):
    n,t=25,11
    if not receipts:assert cubes.verify(n,t) is None
    cubes.summarize(n,t,1)
    folder,digest,defer,outputs=cubes.roots(n,t)
    assert not outputs
    assert len(defer)==147
    src={p:replay.digest(Path('tools')/p) for p in ('sparse.py','cubes.py')}
    store=replay.Log/'n25b11'
    assert {p.name for p in store.glob('*.json')}=={f'{i}.json' for i in defer}
    for i,pair in defer.items():
        path=folder/f'r{i}.gz'
        record=json.loads((store/f'{i}.json').read_text())
        expected={'root':list(pair),'proof':replay.digest(path),'checker':src}
        assert record=={'claim':expected,'out':''},i
    main=folder/'main.gz'
    assert digest==replay.digest(main)
    raw=gzip.decompress(main.read_bytes())
    assert len(raw)%4==0
    return Counter(roots=945,nodes=len(raw)//4,sat=len(defer))

def run(top,receipts):
    base=replay.inventory()
    cnt=replay.euler(base,26)
    jobs=list(replay.plan(top))
    replay.check_plan(jobs,cnt,top)
    replay.Log.mkdir(exist_ok=True)
    replay.mass(base,receipts)
    sums=Counter()
    done=Counter()
    for p in jobs:
        if p.n==25 and p.lo==11:
            assert p==replay.Job(25,'t11',11,11,0,1,True)
            assert cnt[p.n,11]==945
            line=sparse25(receipts)
        else:line=replay.verify(p,cnt,receipts)
        position=0
        for t in range(p.lo,p.hi+1):
            after=position+cnt[p.n,t]
            done[p.n,t]+=len(range(p.part,after,p.parts))-len(range(p.part,position,p.parts))
            position=after
        assert line['roots']==len(range(p.part,position,p.parts))
        sums.update(line)
    for n in range(3,top+1):
        assert all(done[n,t]==cnt[n,t] for t in range(11,n))
        total=sum(done[n,t] for t in range(11,n))
        if total:print('All T>=11 for n',n,'checked',total,flush=True)
    assert sum(done.values())==sums['roots']
    if top==25:assert sums['roots']==12090597
    print('Local receipts' if receipts else 'Fresh replay','through',top,dict(sums))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--through',type=int,default=25,choices=range(17,26))
    p.add_argument('--receipts',action='store_true')
    args=p.parse_args()
    run(args.through,args.receipts)

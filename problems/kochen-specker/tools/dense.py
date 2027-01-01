"""Audit every partition of the specified complete order-26 layers."""
from collections import Counter
import argparse
import replay

if not __debug__:
    raise SystemExit("Run without -O.")


def jobs(t):
    assert 13<=t<=20
    size=128 if t in (13,14) else 1
    for q in range(size):
        tag=f't{t}' if size==1 else f't{t}-{q:03}'
        yield replay.Job(26,tag,t,t,q,size,True)


def verify(first=14,prior=False,prepare=None):
    assert first in (13,14,15)
    counts=replay.euler(replay.inventory(),26)
    grand=Counter()
    for t in range(first,21):
        total=Counter()
        kinds=Counter()
        for job in jobs(t):
            if prepare is not None:
                prepare(job)
            total.update(replay.verify(job,counts,prior))
            _,text,proof=replay.paths(job)
            if text.stat().st_size:
                kinds.update(replay.obligations(job,text.read_bytes(),proof,counts))
        assert total['roots']==counts[26,t] and sum(kinds.values())==total['obligations']
        grand.update(total)
        print("Layer",t,dict(total),"geometry",dict(kinds),flush=True)
    assert grand['roots']==sum(counts[26,t] for t in range(first,27))
    print('Order 26, at least',first,'bases',dict(grand),flush=True)


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--first',choices=(13,14,15),default=14,type=int)
    a.add_argument('--receipts',action='store_true')
    opts=a.parse_args()
    verify(opts.first,opts.receipts)

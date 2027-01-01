"""Audit every partition of the specified complete order-26 layers."""
from collections import Counter
from math import comb
from pathlib import Path
import argparse
import json
import replay

if not __debug__:
    raise SystemExit("Run without -O.")


def jobs(t):
    assert 13<=t<=20
    size=128 if t in (13,14) else 1
    for q in range(size):
        tag=f't{t}' if size==1 else f't{t}-{q:03}'
        yield replay.Job(26,tag,t,t,q,size,True)


def product(inventory):
    """Choose a multiset from each connected bucket, truncated at order 26."""
    rows=Counter({(0,0):1})
    for (v,b),c in inventory.items():
        for (n,t),a in list(rows.items()):
            for j in range(1,(26-n)//v+1):
                rows[n+j*v,t+j*b]+=a*comb(c+j-1,j)
    return rows


def table(counts,path=Path('cert/dense26.txt')):
    rows=path.read_text().splitlines()
    assert rows.pop(0)=='bases part parts roots steps parity frame product sign'
    order=[j for t in range(13,21) for j in jobs(t)]
    assert len(rows)==len(order)==262
    result={}
    for j,line in zip(order,rows):
        t,r,q,n,w,p,f,g,s=map(int,line.split())
        assert (t,r,q)==(j.lo,j.part,j.parts)
        assert n==len(range(r,counts[26,t],q)) and w>=n>0
        assert min(p,f,g,s)>=0 and p+f+g+s<=w
        result[j]=(n,w,p,f,g,s)
    assert sum(a[0] for a in result.values())==sum(counts[26,t] for t in range(13,27))
    return result


def inventory_check():
    bucket=replay.inventory()
    counts=replay.euler(bucket,26)
    other=product(bucket)
    assert all(counts[n,t]==other[n,t] for n in range(3,27) for t in range(27))
    assert sum(other[n,t] for n,t in other if n==26)==61790826
    return counts,table(counts)


def compare(j,reference,result,kinds):
    # inspect() has checked the entire line, including outputs and missing count.
    log=replay.Log/f'{j.n}-{j.tag}.log'
    row=log.read_text().splitlines()[-2].split()
    assert row[0]==f'T{j.lo}' and row[7]=='parity' and row[9]=='frame'
    assert set(kinds)<={'P','S'} and sum(kinds.values())==result['obligations']
    actual=(result['roots'],result['nodes'],int(row[8]),int(row[10]),kinds['P'],kinds['S'])
    assert reference[j]==actual,(j,reference[j],actual)


def release(j,created):
    """Remove only a proof made in this run and unchanged since replay."""
    if created is None:
        return
    stream=replay.paths(j)[0]
    receipt=json.loads((replay.Log/f'{j.n}-{j.tag}.json').read_text())
    assert receipt['job']==list(j) and receipt['sha256'][str(stream)]==replay.digest(stream)
    now=stream.lstat()
    assert not stream.is_symlink() and now.st_nlink==1 and now.st_size>0
    assert (now.st_dev,now.st_ino,now.st_size,now.st_mtime_ns)==(
        created.st_dev,created.st_ino,created.st_size,created.st_mtime_ns)
    stream.unlink()


def verify(first=13,prior=False,prepare=None,discard_new=False):
    assert first in (13,14,15)
    assert not discard_new or (prepare is not None and not prior)
    counts,reference=inventory_check()
    grand=Counter()
    for t in range(first,21):
        total=Counter()
        kinds=Counter()
        for j in jobs(t):
            created=prepare(j) if prepare is not None else None
            result=replay.verify(j,counts,prior)
            _,text,proof=replay.paths(j)
            current=replay.obligations(j,text.read_bytes(),proof,counts)
            compare(j,reference,result,current)
            total.update(result)
            kinds.update(current)
            if discard_new:release(j,created)
        assert total['roots']==counts[26,t] and sum(kinds.values())==total['obligations']
        grand.update(total)
        print("Layer",t,dict(total),"geometry",dict(kinds),flush=True)
    assert grand['roots']==sum(counts[26,t] for t in range(first,27))
    print('Order 26, at least',first,'bases',dict(grand),flush=True)


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--first',choices=(13,14,15),default=13,type=int)
    a.add_argument('--receipts',action='store_true')
    a.add_argument('--counts-only',action='store_true',help='audit the split, without verifying exclusions')
    opts=a.parse_args()
    if opts.counts_only:
        _,ref=inventory_check()
        print(len(ref),'parts,',sum(x[0] for x in ref.values()),'roots. Counts only.')
    else:
        verify(opts.first,opts.receipts)

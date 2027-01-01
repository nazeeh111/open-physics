"""Check every marking on the 2,611 small graphs in the December 29 rigidity data."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import hashlib,sys
from check import decode
if not __debug__:raise SystemExit('Enable assertions.')
@lru_cache(None)
def tables(n):
    # Bit k represents the assignment with ones at the set bits of k.
    universe=(1<<(1<<n))-1
    one=[(universe//((1<<(1<<i))+1))<<(1<<i) for i in range(n)]
    assert all(m.bit_count()==(1<<(n-1)) for m in one)
    assert all(all((m>>k&1)==(k>>i&1) for i,m in enumerate(one)) for k in (0,1,5,17,(1<<n)-1))
    return universe,one
def cases(path):
    raw=path.read_bytes()
    assert hashlib.sha256(raw).hexdigest()=='ae7c25b66c52f30a35089946766475d42220451d9eeff15b771ff359f53c68c5'
    rows=raw.splitlines()
    assert len(rows)==2611
    kinds=Counter();sizes=Counter();witness=Counter()
    for row in rows:
        g=decode(row);n=len(g)
        assert n in (14,15,16)
        sizes[n]+=1
        valid,x=tables(n)
        for i in range(n):
            for j in g[i]:
                if j>=i:continue
                valid&=~(x[i]&x[j])
                for k in g[i]&g[j]:
                    if k<j:valid&=x[i]|x[j]|x[k]
        never=[i for i,v in enumerate(x) if not valid&v]
        forced=[i for i,v in enumerate(x) if not valid&~v]
        pairs=[(i,j) for i,j in combinations(range(n),2) if not valid&~(x[i]|x[j])]
        assert never or forced or pairs
        if not valid:k='no solution'
        elif never:k='forbidden mark'
        elif forced:k='required mark'
        else:k='unavoidable pair'
        kinds[n,k]+=1
        witness['zero']+=bool(never)
        witness['one']+=bool(forced)
        witness['pair']+=bool(pairs)
    print('Rows by size',dict(sizes))
    print('First applicable exclusion',dict(kinds))
    print('Rows meeting each criterion',dict(witness))
    print('All',len(rows),'rows contradict free choice of a mark or simultaneous omission of two marks.')
if __name__=='__main__':cases(Path(sys.argv[1] if len(sys.argv)>1 else 'scratch/forced16.g6'))

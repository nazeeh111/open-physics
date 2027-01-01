from graphs import *
from collections import Counter,defaultdict
from time import monotonic
def canon(A):
    """Individualize each nonsingleton cell in turn, keep minimum common representation."""
    n=len(A)
    def refine(partition):
        while True:
            out=[]
            for m in partition:
                cells=defaultdict(int)
                for i in bits(m):
                    cells[tuple((A[i]&c).bit_count() for c in partition)] |= 1<<i
                out.extend(cells[k] for k in sorted(cells))
            if len(out)==len(partition): break
            partition=out
        if len(out)==n:
            return tuple(sum(1<<j for j,c in enumerate(out) if c&A[m.bit_length()-1]) for m in out)
        k=min((m.bit_count(),i) for i,m in enumerate(out) if m&(m-1))[1]
        return min(refine(out[:k]+[1<<i,out[k]^(1<<i)]+out[k+1:]) for i in bits(out[k]))
    return refine([(1<<n)-1])
def main():
    start=monotonic()
    counts=Counter()
    keys={}
    for n,i,s in readcases():
        A=g6(s)
        assert len(A)==n and encode(A)==s
        assert min(map(int.bit_count,A))>=3 and max((a&b).bit_count() for a,b in combinations(A,2))<=1
        assert set(sum(triangles(A),()))==set(range(n))
        assert color(A) is None, (n,i)
        key=canon(A)
        counts[n,'lines']+=1
        counts[n,'classes']+=int(key not in keys)
        if key not in keys: counts[n,'bases',len(triangles(A))]+=1
        keys[key]=(n,i)
    for k in sorted(counts):print(*k,counts[k])
    print('seconds',round(monotonic()-start,3))
if __name__=='__main__': main()

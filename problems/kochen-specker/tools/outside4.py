"""Complete the height-two box calculation for four external rays.
First verify the proofs for zero to three exceptions and the two forced
marks test. No search program from src/ is imported by this file.
"""
from shellhost import orth,plane,graph,host
from shells import check,orbit
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import lzma,json
if not __debug__:raise SystemExit('Enable assertions.')
def enumerate4():
    H,X=host();high=set(X)-set(H);low_frozen=set(X)
    @lru_cache(None)
    def old(v):
        return frozenset(h for h in H if orth(v,h))
    @lru_cache(None)
    def contributes(v):
        return any(orth(a,b) for a,b in combinations(old(v),2))
    assert all(len(old(a))>=2 and (len(old(a))<=2 or not contributes(a)) for a in high)
    contacts={a:{plane(a,b) for b in H}-low_frozen for a in high}
    assert all(len(old(x))==1 for a in high for x in contacts[a])
    def fits(a,b,x,y):
        # Check degree and basis incidence for all new rays, allowing
        # all 49 old rays for these necessary tests.
        t=(x,y,a,b)
        for v in t:
            added=[k for k in t if orth(k,v)]
            if len(added)+len(old(v))<3:return False
            if contributes(v) or any(old(k)&old(v) for k in added):continue
            if not any(orth(j,k) for j,k in combinations(added,2)):return False
        return True
    representatives={orbit(e) for e in combinations(high,2)}
    print('Independent pairs of high directions up to symmetry',len(representatives),flush=True)
    two=set();three=set()
    for a,b in sorted(representatives):
        # Two low vertices must be joined. Otherwise both would be joined
        # to both high vertices, impossible in a square-free graph.
        # At least one of them uses an old contact, since a,b have only
        # one common perpendicular. The other may be this perpendicular.
        meet=plane(a,b)
        options=contacts[a]|contacts[b]
        for x in options:
            if meet not in low_frozen and orth(x,meet) and fits(a,b,x,meet):two.add(orbit((a,b,x,meet)))
            for y in options:
                if y<x and orth(x,y) and fits(a,b,x,y):two.add(orbit((a,b,x,y)))
        # With three high vertices a low vertex is perpendicular to at
        # least two high ones. Run this case for every such pair.
        if meet in low_frozen:continue
        assert len(old(meet))<=1
        for v in high-{a,b}:
            if not old(meet) and not orth(meet,v):continue
            if not orth(a,b) and not (old(meet)&(old(a)|old(b))) and not orth(meet,v):continue
            if fits(a,b,meet,v):three.add(orbit((a,b,meet,v)))
    print('Mixed cases',len(two),'with two high vertices and',len(three),'with three',flush=True)
    assert two.isdisjoint(three)
    return H,two|three
def verify():
    H,pending=enumerate4();stats=Counter()
    assert len(pending)==35
    with lzma.open('cert/shell/four.xz','rt') as f:
        for line in f:
            x,steps=json.loads(line)
            g=tuple(map(tuple,x))
            assert g in pending
            pending.remove(g)
            b,w,p=check(H,'b',g,steps)
            stats.update(sets=1,blocks=b,colourings=w)
            stats['peak']=max(stats['peak'],p)
            if not len(pending)%10:print(len(pending),'left',flush=True)
    assert not pending
    print('Verified four-ray mixed cases',dict(stats))
if __name__=='__main__':verify()

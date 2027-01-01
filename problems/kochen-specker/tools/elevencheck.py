"""Independent rational price table and exhaustive labelled shared graphs.

There is no loading of an arrangement census or use of the primary
canonicalization routine. Rows below are prices in millionths.
"""
from fancheck import R,Box,both,aggregate
from collections import Counter
from itertools import combinations,product
from functools import lru_cache
from pathlib import Path
import json
if not __debug__:raise SystemExit('Enable assertions.')
prices={1:[[0,15553,31105,33729,36353]],
        2:[[0,23494,46988,55552,62210],[15553,38203,54599,62210],
           [31105,53473,62210],[46658,62210],[62210]],
        3:[[0,28080,56160,70482],[23494,51574,70482],[46988,70482],[70482]]}
def verify_numbers():
    from fancheck import check
    check()
    @lru_cache(None)
    def quarter(n):return n*both(R(1,n))[0]-Box(R(1,3),R(1,3))
    unit=quarter(2)
    @lru_cache(None)
    def A(n):return aggregate(n)[0]
    for k,fields in prices.items():
        for a,values in enumerate(fields):
            for d,c in enumerate(values):
                m=a+d
                if not m:assert c==0;continue
                if k==1:q=quarter(1+d//2)+quarter(1+(d+1)//2)
                if k==3:
                    q=3*A(3) if m==3 else a*A(3)+R(3*d,2)*A(R(8,3))
                if k==2:
                    if m==4:q=2*A(4)
                    elif d==0:q=a*unit
                    elif m==3 and a==0:
                        assert c==55552
                        continue
                    elif m==3 and a==1:
                        assert c>=53904
                        q=2*unit+A(3)
                    elif a==0:q=d*A(3)
                    else:
                        assert a in (1,2) and d==1
                        x=R([0,58435,55603][a],100000)
                        y=Box(R(-a-2,3),R(-a-2,3));z=Box(0,0)
                        for i,j,b in [(a+1,0,1),(a,1,-1),(2,1,R(-1,2))]:
                            f,h=both(j+b*x)
                            y+=i*f;z+=i*b*h
                        for u in (0,1):(y+(u-x)*z).below(R(c,10**6))
                        q=(a+1)*unit
                q.below(R(c,10**6))
    (3*unit).below(R(46658,10**6))
    print('All prices checked by inverse cosine intervals.',flush=True)
def bounds():
    rows=json.loads(Path('cert/prices.json').read_text())
    assert len(rows)==5
    for r in rows:
        assert len(r)==12 and all(type(v)==int for v in r)
        assert min(r[3:])>=0
    @lru_cache(None)
    def best(k,s,a,same):
        ans=[-10**14]*len(rows)
        # Enumerate multisets of new neighbours by their multiplicities.
        from itertools import combinations_with_replacement
        for e in range(5):
            if not e and (k==1 or a<2):continue
            if k==3 and a+e<2:continue
            for pals in combinations_with_replacement([1,2,3],e):
                b=s+sum(pals)
                if k+b>(5 if k==1 else 6):continue
                base=prices[k][0 if k==1 else a][e]
                if k==2 and a==2 and same and e==1:base=46658
                for j,C in enumerate(rows):
                    X,Y,Z=C[:3];adjust=((0,-X,-Y),(X,0,-Z),(Y,Z,0))
                    val=1000*base
                    for t in pals:
                        val+=adjust[k-1][t-1]
                        val+=-C[3*k+t-1] if b==4 else C[3*t+k-1]
                    ans[j]=max(ans[j],val)
        return tuple(ans)
    return best
def enumerate_all():
    best=bounds()
    @lru_cache(None)
    def test(T):
        freq=Counter(v for b in T for v in b)
        top=[0]*5
        for i,k in freq.items():
            paired=[tuple(freq[j] for j in b if j!=i) for b in T if i in b]
            near=[v for x in paired for v in x if v>1]
            score=best(k,sum(v-1 for v in near),len(near),any(min(x)>1 for x in paired))
            top=[a+b for a,b in zip(top,score)]
        return min(top)>=10**9
    for n in range(26,31):
        savings=33-n
        total=Counter()
        for q in range(1+savings//2):
            k=(3,)*q+(2,)*(savings-2*q)
            v=len(k)
            # Generate every labelled assignment of neighbours with
            # smaller index. No rejection other than a four-cycle.
            def extend(adj):
                i=len(adj)
                if i<v:
                    for mask in range(1<<i):
                        # A second length-two path from i to j is forbidden.
                        if any((mask&r).bit_count()>1 for r in adj):continue
                        add=tuple(r|(((mask>>j)&1)<<i) for j,r in enumerate(adj))
                        yield from extend(add+(mask,))
                    return
                L=[]
                for a,b in combinations(range(v),2):
                    if not (adj[a]>>b)&1:continue
                    z=adj[a]&adj[b]
                    if not z:L.append((a,b))
                    elif z.bit_length()-1>b:L.append((a,b,z.bit_length()-1))
                for a,h in enumerate(k):
                    d=h-sum(a in B for B in L)
                    if d<0:return
                    L.extend([(a,)]*d)
                if len(L)>11:return
                loose=11-len(L)
                L.extend([()]*loose)
                r=v;T=[]
                for B in L:
                    u=r+3-len(B)
                    T.append(B+tuple(range(r,u)))
                    r=u
                assert r==n
                yield (max(k),loose if test(tuple(T)) else -1)
            total.update(extend(()))
        assert sum(v for (k,z),v in total.items() if z>=0)>0
        assert not any(z==0 or n<28 and z>0 and k==3 or n<28 and z==1 for k,z in total)
        print(n,'labelled graphs with labels grouped by multiplicity',sum(total.values()),
              'surviving by multiplicity and number of isolated bases',sorted((k,z,v) for (k,z),v in total.items() if z>=0),flush=True)
if __name__=='__main__':
    verify_numbers()
    enumerate_all()

"""Check the signed-incidence obstruction on a 28-vertex graph and real examples."""
from collections import Counter
from itertools import combinations,combinations_with_replacement
from pathlib import Path
import json
from sparse import contradiction
from sign_check import sign_check

if not __debug__:
    raise SystemExit("Require assertions.")


def incidence(triples,n):
    """Return either values summing to 1, or a signed elimination witness, over F3."""
    echelon={}
    for index,block in enumerate(triples):
        assert len(set(block))==3 and all(0<=v<n for v in block)
        row=[int(k in block) for k in range(n)]+[1]
        coeff=[int(k==index) for k in range(len(triples))]
        for col in range(n):
            a=row[col]
            if not a:continue
            if col not in echelon:
                echelon[col]=([v*a%3 for v in row],[v*a%3 for v in coeff])
                break
            known,proof=echelon[col]
            row=[(x-a*y)%3 for x,y in zip(row,known)]
            coeff=[(x-a*y)%3 for x,y in zip(coeff,proof)]
        else:
            if row[n]:
                signs=[0 if c==0 else 1 if c==1 else -1 for c in coeff]
                assert sum(signs)%3
                for k in range(n):
                    assert not sum(r for r,B in zip(signs,triples) if k in B)%3
                return None,signs
    value=[0]*n
    for j in sorted(echelon,reverse=True):
        row,_=echelon[j]
        value[j]=(row[n]-sum(x*y for x,y in zip(value,row)))%3
    assert all(sum(value[j] for j in B)%3==1 for B in triples)
    return value,None


def triples(G):
    return [(a,b,c) for a,b in combinations(range(len(G)),2) if a in G[b]
            for c in sorted(G[a]&G[b]) if c>b]


def graph(word):
    # Seven blocks of four vertices. A digit glues two blocks by an XOR matching.
    G=[set() for i in range(28)]
    assert len(word)==28 and set(word)<=set('0123')
    for (a,b),v in zip(combinations_with_replacement(range(7),2),map(int,word)):
        if not v:continue
        for k in range(4):
            x,y=4*a+k,4*b+(v^k)
            assert x!=y
            G[x].add(y);G[y].add(x)
    return G


def check():
    # Enumerate the possible multiplicities of the signed list.
    counts=set()
    for t in range(1,21):
        for n in range(27,3*t//2+1):
            for c in range(n+1):
                s=3*t-2*n-2*c
                for a in range(3,s+1):
                    b=s-a
                    if a>b and (a-b)%3 and (t-a+b)%2==0:
                        counts.add((t,n,a,b,c))
    assert counts=={(20,28,4,0,0),(20,28,3,1,0),(20,27,4,0,1),
                    (20,27,3,1,1),(20,27,5,1,0),(20,27,4,2,0)}
    first=None
    maps=[
        (tuple(range(7)),(0,)*7),
        ((0,5,6,1,2,3,4),(0,2,2,3,3,1,1)),
        ((0,5,6,2,1,4,3),(0,2,2,3,3,1,1)),
        ((0,2,1,4,3,6,5),(0,)*7),
    ]
    for number,word in enumerate((
        '0112233002310002210031003000',
        '0112233001330001230021002000',
        '0112233001023031300002021000',
        '0112233002012032010030013000',
    )):
        G=graph(word)
        if first is None:first=G
        blocks,signs=maps[number]
        pi=[4*blocks[x]+(y^signs[x]) for x in range(7) for y in range(4)]
        assert sorted(pi)==list(range(28))
        for v in range(28):
            assert {pi[u] for u in first[v]}==G[pi[v]]
        assert max(len(i&j) for i,j in combinations(G,2))==1
        assert not contradiction(G)
        if number==0:sign_check(G,[])
        F=triples(G)
        assert len(F)==20 and sum(map(len,G))==120
        assert all(len(G[i]&G[j])==1 for i in range(28) for j in G[i])
        H=[row for row in F if min(row)<4]
        K=[row for row in F if min(row)>=4]
        assert Counter(x for B in H for x in B)==Counter({j:3 if j<4 else 1 for j in range(28)})
        assert Counter(x for B in K for x in B)==Counter(range(4,28))
        answer,proof=incidence(F,28)
        assert answer is None and 0 not in proof
        for j in range(len(F)):
            assert incidence(F[:j]+F[j+1:],28)[0] is not None
        print('Rejected',word,'with',len(H),'positive and',len(K),'negative bases.')
    # Each of these 27 rays occurs twice in the real example in CORE.md.
    F=[(i,9+i,18+i) for i in range(9)]
    for i in range(9):
        # Reflect about azimuth zero and use the rotation increments of 40 degrees.
        F.append(((-i)%9,9+(-5-i)%9,18+(-11-i)%9))
    assert len(set(F))==18 and incidence(F,27)[0] is not None
    V=json.loads(Path('cert/upper.json').read_text())['rays']
    G=[{j for j,u in enumerate(V) if not sum(a*b for a,b in zip(u,v))} for v in V]
    F=triples(G)
    assert len(V)==31 and len(F)==17 and incidence(F,31)[0] is not None
    print('The 27-ray and Conway–Kochen examples admit modular solutions.')
    print('Four labellings of one graph. All 20 single-basis omissions pass in each.')


if __name__=='__main__':
    check()

"""Independent replay of the split identities and stabilizer-word obstruction.

No third-party modules or solver. All polynomial coefficients are integers.
The graph reduction uses vertex extensions up to permutation, independently
of the orbit traversal used in certificate discovery. Run with Python >=3.10.
"""
import itertools as it
import json
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb
from pathlib import Path


def require(test, where):
    if not test:
        raise ValueError(where)


def kraw(n, a, b):
    return sum((-1)**t * 3**(a-t) * comb(b,t) * comb(n-b,a-t)
               for t in range(a+1))


def split():
    """Check both linear identities on every coordinate, clearing 128."""
    for i, j in it.product(range(2),range(7)):
        def A(a,b):
            return 128*int((a,b) == (i,j))

        def B(a,b):
            return 3*kraw(1,a,i)*kraw(6,b,j)

        def S(a,b):
            return (-1)**(i+j)*B(a,b)

        def D(a,b):
            return B(a,b)-A(a,b)

        left = 12*A(0,0)-14*(A(1,0)+A(1,1))
        right = (10*A(0,1)+4*A(0,2)+9*A(0,3)+14*A(1,0)+12*A(1,2)
                 +3*A(1,3)+8*S(0,1)+16*S(1,0))
        corr = 48*D(0,0)+20*D(0,1)+8*D(0,2)+8*D(1,0)+4*D(1,1)
        require(left == right-corr, ('split',i,j,left,right,corr))
    for w in range(8):
        A = lambda j: 128 * int(w==j)
        B = lambda j: 3*kraw(7,j,w)
        S = lambda j: (-1)**w*B(j)
        D = lambda j: B(j)-A(j)
        v=A(0)-5*A(1)-A(2)-3*A(3)-4*(S(0)+S(1))
        require(v == -10*D(0)-4*D(1)-2*D(2),('unmarked',w))
    print('Both enumerator identities verified on the coordinate basis')


def decode(number, n=7):
    require(type(number) is int and 0<=number<1<<comb(n,2), 'graph range')
    adj=[0]*n
    for v in range(n):
        for u in range(v):
            if number&1:
                adj[u] |= 1<<v
                adj[v] |= 1<<u
            number >>= 1
    return tuple(adj)


@lru_cache(maxsize=None)
def canonical(G):
    """Use one invariant color refinement and exhaust all tied labels."""
    classes=defaultdict(list)
    for v,row in enumerate(G):
        degrees=sorted(d.bit_count() for u,d in enumerate(G) if row>>u & 1)
        classes[(row.bit_count(), *degrees)].append(v)
    choices=[it.permutations(classes[c]) for c in sorted(classes)]
    def relabel(q):
        p=sum(q,())
        return tuple(sum((G[v]>>u & 1)<<t for t,u in enumerate(p)) for v in p)
    return min(map(relabel,it.product(*choices)))


def graph_classes():
    """Any graph arises by adding one vertex to a smaller graph."""
    graphs={()}
    counts=[]
    for m in range(7):
        graphs={canonical(tuple(row | ((a>>v&1)<<m) for v,row in enumerate(G))+(a,))
                for G in graphs for a in range(1<<m)}
        counts.append(len(graphs))
    print('Permutation classes for n=1 through 7', counts)
    return graphs


def complement(G,i):
    return canonical(tuple((d^(G[i] & ~(1<<j))) if d>>i&1 else d
                           for j,d in enumerate(G)))


def products(G):
    """Enumerate X^t Z^z with support one or two. Use graph-state labels."""
    records=set()
    for t in range(128):
        g=0
        for i,neighbors in enumerate(G):
            if t >> i & 1:
                g ^= neighbors
        for z in range(128):
            if 0 < (t|z).bit_count() <= 2:
                records.add((g^z,t))
    require(len(records)==210,'Pauli count')
    return records


def eligible(G):
    # A nontrivial graph stabilizer labelled by t acts on supp(t) union supp(Gt).
    for t in range(1,128):
        if t.bit_count()>2:
            continue
        z=0
        for i,row in enumerate(G):
            if (row&t).bit_count()&1:
                z |= 1<<i
        if (t|z).bit_count()<=2:
            return False
    return True


def cover(roots):
    still={G for G in graph_classes() if eligible(G)}
    count=len(still)
    for root in roots:
        pending={canonical(decode(root))}
        reached=set()
        while pending:
            G=pending.pop()
            if G in reached:
                continue
            reached.add(G)
            pending.update(complement(G,i) for i in range(7))
        require(reached<=still, ('overlap or ineligible orbit',root))
        still.difference_update(reached)
        print('Graph',root,'covers',len(reached),'permutation classes')
    require(not still,('uncovered graphs',still))
    print('All',count,'eligible permutation classes covered')


def pair(a,b):
    return ((a,b),1) if a<b else ((b,a),-1)


def replay(g, certificate):
    G=decode(g)
    ops=products(G)
    seen={s for s,t in ops}
    require(0 not in seen, ('bad representative',g))
    holes=set(range(1,128))-seen
    # The indeterminates are p_ij = -p_ji for i,j in holes. Expand
    # twice the real part by adjoining the complex conjugate in each term.
    lhs=Counter()
    for item in certificate:
        require(len(item)==4 and all(type(x) is int for x in item),'integer quadruple')
        s,t,a,c=item
        require((s,t) in ops and a in holes and (a^s) in holes, ('bad term',item))
        for x in holes:
            if (x^s) not in holes or x==a:
                continue
            left,sig=pair(x,a)
            right,tau=pair(x^s,a^s)
            weight=c*sig*tau*(-1)**((t&x).bit_count())
            lhs[left,right]+=weight
            lhs[right,left]+=weight
    target=Counter({(p,p):2 for p in it.combinations(sorted(holes),2)})
    require(lhs==target, ('coefficient mismatch',g))
    print('Graph',g,'holes',len(holes),'terms',len(certificate),
          'norm coefficients',len(target),'sum of absolute multipliers',sum(abs(r[3]) for r in certificate))
    return sorted(holes)


def load():
    data=json.loads(Path(__file__).with_name('graph.json').read_text())
    return {int(k):v for k,v in data.items()}


if __name__=='__main__':
    split()
    certs=load()
    cover(certs)
    for code,items in certs.items():
        replay(code,items)

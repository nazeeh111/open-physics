"""Derive the necessary signs afresh. Verify a parity decision tree by reduction."""
from itertools import combinations
from math import comb
def sign_check(G,proof):
    n=len(G)
    # 0 = positive, 1 = negative. Each outer bit is a distinct unknown.
    def scalar(a,b):
        i,j=sorted((a,b))
        return 0 if i==j else 1<<(1+comb(j,2)+i)
    def volume(i,j,k):
        a,b,c=sorted([i,j,k])
        r=1<<(1+comb(n,2)+comb(c,3)+comb(b,2)+a)
        return r if (i,j,k) in [(a,b,c),(b,c,a),(c,a,b)] else r^1
    known={(i,i) for i in range(n)}
    eq=set();tests=set()
    for i in range(n):
        for j in G[i]:
            for k in G[j]-{i}:
                for l in G[k]-{i,j}:
                    known.add((i,l))
                    eq.add(volume(i,j,k)^volume(j,k,l)^scalar(i,l))
    def cancel(*terms):
        signs=[];required=False
        for s,v in terms:
            if any(b in G[a] for a,b in v):continue
            required |= all(e in known for e in v)
            for a,b in v:s^=scalar(a,b)
            signs.append(s)
        if not required:return
        if len(signs)==1:eq.add(1)
        if len(signs)==2:eq.add(1^signs[0]^signs[1])
        if len(signs)==3:
            a,b,c=signs
            tests.add((a^b,b^c))
    # det(u,v,i) det(w,z,j) (i.j) - (u.w)(v.z) + (u.z)(v.w) = 0.
    fans=[(a,b,i) for i,N in enumerate(G) for a,b in combinations(sorted(N),2)]
    for (a,b,i),(c,d,j) in combinations(fans,2):
        cancel((volume(a,b,i)^volume(c,d,j),[(i,j)]),
               (1,[(a,c),(b,d)]),(0,[(a,d),(b,c)]))
    for i,N in enumerate(G):
        for a,b,c,d in combinations(sorted(N),4):
            cancel((volume(i,a,b)^volume(i,c,d),[]),
                   (1^volume(i,a,c)^volume(i,b,d),[]),
                   (volume(i,a,d)^volume(i,b,c),[]))
    for a,b,c in combinations(range(n),3):
        if b in G[a] and c in G[b] and a in G[c]:
            for i,N in enumerate(G):
                for j in N:
                    if i<j:cancel(*[(0,[(i,r),(j,r)]) for r in (a,b,c)])
    def replay(tree,base,forces,remaining):
        def normal(row):
            r=0
            while row>1:
                k=row.bit_length()-1
                if k in base:row^=base[k]
                else:r^=1<<k;row^=1<<k
            return row|r
        while forces:
            for row in forces:
                p=normal(row)
                if p==1:return True
                if p:base[p.bit_length()-1]=p
            forces=set();left=set()
            for u,v in remaining:
                a,b=normal(u),normal(v)
                # Nonzero difference required in at least one of these two parities.
                if 1 in (a,b,a^b):continue
                if 0 in (a,b,a^b):forces.add(1^(a|b))
                else:left.add((a,b))
            remaining=left
        assert len(tree)==3,'missing split'
        x,l,r=tree
        z=int(x,16)
        assert z>1
        return replay(l,base.copy(),{z},remaining) and replay(r,base.copy(),{z^1},remaining)
    assert replay(proof,{},eq,tests)

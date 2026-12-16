"""Null and massive polarizations and exact dyadic checks for localized Ward motion."""
from fractions import Fraction as Q
from itertools import product

def rank_basis(pairs, conservation):
    # p,n,e_1,e_2 with infinitesimal null rotations n to e_a and e_a to p.
    vecs=[]
    for i,j in pairs:
        B=lambda u,v: int(tuple(sorted((u,v)))==(i,j))
        uvec=[]
        for a in (2,3):
            def N(u,v):
                return int((u,v) in ((a,1),(0,a)))
            for u,v in pairs:
                uvec.append(sum(N(u,l)*B(l,v)+B(u,l)*N(v,l) for l in range(4)))
        if conservation:
            uvec.extend(B(u,1) for u in range(4))
        vecs.append(list(map(Q,uvec)))
    pivots={}
    for vec in vecs:
        for h,pv in sorted(pivots.items()):
            if vec[h]:
                vec=[x-vec[h]*y for x,y in zip(vec,pv)]
        if any(vec):
            h=next(i for i,x in enumerate(vec) if x)
            pivots[h]=[x/vec[h] for x in vec]
    return len(pivots)

pairs=[(i,j) for i in range(4) for j in range(i,4)]
assert 10-rank_basis(pairs,False)==2
assert 10-rank_basis(pairs,True)==1

def pol(i,j,k,l):
    return Q((i==k)*(j==l)+(i==l)*(j==k),2)-Q((i==j)*(k==l),3)
assert pol(3,1,3,1)+pol(3,2,3,2)==1
assert pol(3,3,3,3)==Q(2,3)
for i,j in product(range(1,4), repeat=2):
    assert sum(pol(i,j,k,k) for k in range(1,4))==0


# σ is placed at either endpoint side of each shell. h_j=1/(j+2)
# makes µ finite with a divergent sum of h_j. Test exact finite prefixes.
cnt=0
for weight in (Q(1,4)+Q(1,1000), Q(5,8), Q(1)):
    for n in range(32):
        h=lambda j:Q(1,j+2)
        s=lambda j:Q(2)**(-j)
        terms=range(n-1,52)
        q2=sum((s(j)/s(n))**2*weight*h(j)**2 for j in terms)
        assert h(n)**2/4 <= q2
        assert q2 <= sum(s(j)/s(n)*h(j) for j in terms)**2
        for E in (Q(3,2)*s(n), 2*s(n)):
            sig=weight*s(n)**2
            assert E*E-sig >= Q(5,4)*s(n)**2
        assert h(n)/2 <= sum(h(j) for j in terms)
        cnt+=1
assert sum(Q(1,j+1)**2 for j in range(1,128)) < 1
assert sum(Q(1,j+1) for j in range(1,128)) > 4
print("Null symmetric invariant dimensions 2 then 1, spin projector,",
      cnt, "dyadic comparisons and two infrared controls")

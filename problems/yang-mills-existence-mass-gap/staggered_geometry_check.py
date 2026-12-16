"""Exact controls for the two halves of a shifted parity lattice.

All weights in the interacting scalar transfer tests are integers.  The
group factorization example uses an order-three subgroup of U(1) and a
positive square root obtained at a special coupling.
"""
from itertools import product, permutations
from collections import Counter
from fractions import Fraction as Q


def cubature():
    # For cube roots of unity the Wilson weight has diagonal 1 and
    # off-diagonal 8/9 at exp(-3 beta/2)=8/9. The positive square root
    # has diagonal 7/9 and off-diagonal 4/9.
    J = lambda g,h: Q(7 if g == h else 4,9)
    count = 0
    for g,h in product(range(3),repeat=2):
        W = sum(J(g,c)*J(h,c) for c in range(3))
        assert W == (1 if g==h else Q(8,9))
        for c in range(3):
            assert J(g,c)==J(-g%3,-c%3)
            count += 1
    # Inversion covariance for the non-Abelian permutation representation of S3.
    elems = list(permutations(range(3)))
    mul = lambda u,v: tuple(u[v[i]] for i in range(3))
    inv = lambda u: tuple(u.index(i) for i in range(3))
    tr = lambda u: sum(i==j for i,j in enumerate(u))
    for g,h in product(elems,repeat=2):
        assert tr(mul(g,inv(h))) == tr(mul(inv(g),h))
        count += 1
    return count


def geometry(m,Qh,n):
    length = m*n
    # Actual generator w=(L,0), v=(m,Q) in p,q coordinates.
    def canonical(p,q):
        k,q = divmod(q,Qh)
        return (p-k*m)%length,q
    vertex = Counter()
    boundary = Counter()
    split = Counter()
    ordinary = Counter()
    edges = Counter()
    for i,j in product(range(n),range(2)):
        p0,q0 = i*m,j*(Qh//2)
        for a,b in product(range(m+1),range(Qh//2+1)):
            p,q = p0+a,q0+b
            u = canonical(p,q)
            cnt = int(a in (0,m)) + int(b in (0,Qh//2))
            if (p-q)%2==0:
                vertex[u] += Q(1,2**cnt)
                boundary[u] += cnt
                for dp in (-1,1):
                    if 0<=a+dp<=m and b<Qh//2:
                        edges[u,dp] += 1
            else:
                assert cnt <= 1
                if cnt:
                    split[u] += 1
                else:
                    ordinary[u] += 1
    assert len(vertex) == length*Qh//2
    assert all(v==1 for v in vertex.values())
    assert all(v in (0,2,8) for v in boundary.values())
    assert sum(v==8 for v in boundary.values()) == 2*n
    assert set(split).isdisjoint(ordinary)
    assert len(split)+len(ordinary)==len(vertex)
    assert all(v==2 for v in split.values())
    assert all(v==1 for v in ordinary.values())
    assert all(v==1 for v in edges.values()) and len(edges)==2*len(vertex)
    return len(vertex),len(split)


def matprod(A,B):
    cols = tuple(zip(*B))
    return [[sum(x*y for x,y in zip(row,col)) for col in cols] for row in A]


def trace(A):
    return sum(row[i] for i,row in enumerate(A))


def power_trace(A,n):
    current = A
    for _ in range(n-1):
        current = matprod(current,A)
    return trace(current)


def scalar_test(weights):
    # Each vertex has full weight weights[v]^4.  Each diagonal edge has
    # weight g if both spins agree and 1 otherwise. The p-width is four,
    # q-height four, seam shift four. There are two q halves.
    w0,w1,g = weights
    w = (w0,w1)
    edge = lambda x,y: g if x==y else 1
    X = list(product(range(2),repeat=2))
    A = list(product(range(2),repeat=3))
    def K(r,s,a,b):
        if r!=(a[0],b[0]) or s!=(a[-1],b[-1]):
            return 0
        z = 1
        for u in (a,b):
            z *= w[u[0]]*w[u[1]]**2*w[u[2]]
        for i in (0,1):
            z *= sum(w[h]**4*edge(h,a[i])*edge(h,a[i+1])
                     *edge(h,b[i])*edge(h,b[i+1]) for h in (0,1))
        return z

    def two_step(k):
        layer = list(product(range(2),repeat=k))
        C = []
        for a in layer:
            row = []
            for b in layer:
                z = 1
                for i in range(k):
                    z *= w[a[i]]**2*w[b[i]]**2
                    z *= edge(b[i],a[i])*edge(b[i],a[(i+1)%k])
                row.append(z)
            C.append(row)
        return layer,matprod(C,list(zip(*C)))

    # The q-reflected top half is read in the reverse order.
    E = [[sum(K(r,s,a,b)*K(rr,ss,a,b) for a,b in product(A,repeat=2))
          for s,ss in product(X,repeat=2)] for r,rr in product(X,repeat=2)]
    _,T = two_step(2)
    true = matprod(T,T)
    expected = [[true[i//4][j//4] if i%5==0 and j%5==0 else 0
                 for j in range(16)] for i in range(16)]
    assert E == expected and trace(E)==trace(true)
    # R can be restricted to indices valid at both ends of a cycle.
    indices = [(r,rr,a) for r,rr,a in product(X,X,A)
               if r[1]==rr[1] and r[0]==a[0] and rr[0]==a[2]]
    R = [[sum(K(r,s,a,b)*K(rr,ss,aa,b) for b in A)
          for s,ss,aa in indices] for r,rr,a in indices]
    assert len(indices)==16
    # Direct diagonal transfer over unblocked p-circles.
    checks = 0
    for n in (2,3):
        layer,C = two_step(2*n)
        lookup = {u:i for i,u in enumerate(layer)}
        D = matprod(C,C)
        shifted = sum(D[i][lookup[u[2:]+u[:2]]] for i,u in enumerate(layer))
        assert shifted == power_trace(R,n)
        assert shifted < trace(D)
        checks += 1
    return checks


if __name__ == "__main__":
    print(cubature(), 'orientation checks')
    v = l = 0
    for m,q,n in product((4,8,12,16),(4,8,12,16,20),(2,3,6,7,10)):
        a,b = geometry(m,q,n)
        v += a
        l += b
    print(v,'vertices and', l,'split centers in 100 parity quotients')
    print(sum(scalar_test(params) for params in ((1,1,2),(1,2,3),(3,2,5))),
          'exact staggered traces and missed-shift rejections')

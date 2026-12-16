"""Exact patch, lifted central-cochain and area-normalization controls."""
from itertools import product, combinations
from collections import Counter
from random import Random


def grids():
    shells=[set(u for u in product(range(j+1),repeat=4) if sum(u)<=j) for j in range(4)]
    assert [len(s) for s in shells]==[1,5,15,35]
    labels=set()
    records=0
    for y in shells[2]:
        for i,j in combinations(range(4),2):
            records+=1
            labels.add((y,i)); labels.add((y,j))
            for d,l in ((j,i),(i,j)):
                z=list(y);z[d]+=1
                assert tuple(z) in shells[3]
                labels.add((tuple(z),l))
    assert records==90 and len(labels)<=140
    c=Counter()
    for y in product(range(4),repeat=4):
        for a in shells[2]:
            c[tuple((x+z)%4 for x,z in zip(y,a))]+=1
    assert set(c.values())=={15}
    return len(labels),records,len(c)


def rank2(rows):
    pivots={}
    for r in rows:
        while r:
            i=r.bit_length()-1
            if i in pivots:r^=pivots[i]
            else:
                pivots[i]=r
                break
    return len(pivots)


def counts(shape):
    sites=list(product(*map(range,shape)))
    labels={x:i for i,x in enumerate(sites)}
    def shift(x,k):
        y=list(x); y[k]=(y[k]+1)%shape[k]
        return tuple(y)
    faces=[]
    vertices=[]
    for x in sites:
        for i in range(4):
            vertices.append((1<<labels[x])^(1<<labels[shift(x,i)]))
        for i,j in combinations(range(4),2):
            es=((x,i),(shift(x,i),j),(x,j),(shift(x,j),i))
            faces.append(sum(1<<(4*labels[y]+d) for y,d in es))
    v=len(sites)
    assert rank2(vertices)==v-1
    assert 4*v-rank2(faces)==v+3
    return v+3


def covering():
    tests=0
    for shape in ((2,2,2,2),(2,2,3,2),(3,2,2,2)):
        n=counts(shape)
        for k in (2,3,4,5):
            m=counts(shape[:3]+(shape[3]*k,))
            assert k*n-m==3*(k-1)
            tests+=1
    return tests


def singularity():
    # Matrix representatives in the rotational subgroup of SO(3).
    # Constant commuting stars have identical based faces but unequal
    # quotient classes. The center of SO(3) is trivial.
    I=((1,0,0),(0,1,0),(0,0,1))
    R=((0,-1,0),(1,0,0),(0,0,1))
    assert R!=I
    def mm(a,b):
        return tuple(tuple(sum(x*y for x,y in zip(r,c)) for c in zip(*b)) for r in a)
    def inv(a):return tuple(zip(*a))
    n=0
    for S in product((I,R),repeat=4):
        for i,j in combinations(range(4),2):
            assert mm(mm(S[i],S[j]),mm(inv(S[i]),inv(S[j])))==I
            n+=1
    return n


def det(A):
    M=[row[:] for row in A]
    divisor=1
    for k in range(len(A)-1):
        pivot=M[k][k]
        assert pivot
        for i in range(k+1,len(A)):
            for j in range(k+1,len(A)):
                z,r=divmod(pivot*M[i][j]-M[i][k]*M[k][j],divisor)
                assert not r
                M[i][j]=z
        divisor=pivot
    return M[-1][-1]


def channel(a,b,c,g,h,z):
    # A rectangular twisted linearization with one diagonal row and
    # one nearest-neighbor row per site, tested on exact integer data.
    n=len(a)
    H=[[0]*n for i in range(n)]
    w=[0]*n
    for i in range(n):
        j=(i+1)%n
        t=(z if not j else 1)*b[i]
        H[i][i]+=a[i]**2+c[i]**2
        H[j][j]+=t**2
        H[i][j]+=a[i]*t
        H[j][i]+=a[i]*t
        w[i]+=a[i]*g[i]+c[i]*h[i]
        w[j]+=t*g[i]
    # The squared norm of the orthogonal projection is the ratio
    # of the negative bordered determinant to the Gram determinant.
    return det(H),-det([row+[x] for row,x in zip(H,w)]+[w+[0]])


def bounds():
    rng=Random(92486)
    tests=negative=0
    for n in range(3,7):
        for _ in range(8):
            args=[[rng.randrange(1,6) for i in range(n)] for _ in range(5)]
            base,d=channel(*args,1)
            neg,_=channel(*args,-1)
            cover,e=channel(*(a*2 for a in args),1)
            assert base*neg==cover
            assert 2*d*cover==e*base
            assert base**2!=cover
            alt=[a*2 for a in args]
            alt[3][-1]+=1
            negative+=channel(*alt,1)[1]!=e
            tests+=1
    assert negative
    return tests,negative


if __name__=="__main__":
    print("distinct used links, records, translated overlap checks",*grids())
    print("central fiber dimension comparisons",covering())
    print("commuting ambiguity controls",singularity())
    print("cover determinants and projected norms, independent-noise controls",*bounds())

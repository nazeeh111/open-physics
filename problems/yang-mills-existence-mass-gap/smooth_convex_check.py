"""Independent algebraic controls for smooth-gauge §§7–8."""
from fractions import Fraction as F
from itertools import product
from random import Random


def add(x, y):
    return tuple(a+b for a,b in zip(x,y))


def sub(x, y):
    return tuple(a-b for a,b in zip(x,y))


def dot(x, y):
    return sum(a*b for a,b in zip(x,y))


def hodge(seed):
    # Periodic noncommuting transports by signed 3-cycles of coordinates
    # and quarter turns, both in SO(3). Rows use the adjoint 3-vector frame.
    rng=Random(seed)
    axes=range(4)
    vertices=list(product(range(3), repeat=4))
    rot=((2,3,1),(-2,1,3),(1,-3,2),(3,2,-1))
    g={(x,i):rng.choice(rot) for x in vertices for i in axes}
    def move(a, v, inverse=False):
        v=tuple(v)
        if inverse:
            r=[0,0,0]
            for i,p in enumerate(a):
                r[abs(p)-1]=v[i] if p>0 else -v[i]
            return tuple(r)
        return tuple(v[abs(p)-1] if p>0 else -v[abs(p)-1] for p in a)
    def shift(x,i,k):
        return tuple((v+k*(i==j))%3 for j,v in enumerate(x))
    def D(i,v,adj=False):
        if adj:
            return tuple(sub(z,move(g[y,i],v[ind[y]],True)) for x,z in zip(vertices,v)
                         for y in [shift(x,i,-1)])
        return tuple(sub(z,move(g[x,i],v[ind[shift(x,i,1)]])) for x,z in zip(vertices,v))
    ind={x:n for n,x in enumerate(vertices)}
    v=[tuple(tuple(rng.randrange(-4,5) for _ in range(3)) for x in vertices)
       for i in axes]
    div=tuple(tuple(sum(z) for z in zip(*r)) for r in zip(*(D(i,v[i],True) for i in axes)))
    curl=sum(dot(sub(a,b),sub(a,b)) for i,j in product(axes,repeat=2) if i<j
             for a,b in zip(D(j,v[i]),D(i,v[j])))
    left=curl+sum(dot(x,x) for x in div)
    norm=sum(dot(x,x) for i,j in product(axes,repeat=2) for x in D(i,v[j]))
    comm=2*sum(dot(a,sub(b,c)) for i,j in product(axes,repeat=2) if i<j
               for a,b,c in zip(v[i],D(i,D(j,v[j],True)),D(j,D(i,v[j]),True)))
    assert left==norm+comm
    return int(comm!=0)


def analytic_controls(n):
    eps=F(1,n)
    # For the extreme upper quadratic 3 eps x^2/2 test the tangents
    # at x=0 and y=1, including displacements outside the chart.
    for i in range(-40,41):
        z=F(i,13)
        assert 3*eps*(z-F(1,2)) <= F(9,2)*eps*z*z
    assert 3*eps*(1-F(1,2))>eps
    # Equal covariance Gaussians separated by a mean shift saturate
    # the entropy/Fisher comparison.
    lam=F(n,5)
    shift=F(10,n+1)
    relative=lam*shift**2/2
    fisher=lam**2*shift**2
    assert relative==fisher/(2*lam)
    # For precision [[a,h,c],[h,b,d],[c,d,e]], conditional fluctuations
    # of a and b forces have covariance cd/e. The direct term is -h.
    h,c,d,e=F(1,5),F(n,2*n+1),F(-1,3),F(2*n+1)
    schur=h-c*d/e
    assert -schur == -h+c*d/e
    assert -schur != -h-c*d/e
    # Signed weight for a two-site massive Laplacian using a ratio
    # 1 + sigma/m. The constant direction is the minimum Rayleigh mode.
    m=8*n
    for sigma in (F(1,4),F(3)):
        w=1+sigma/m
        low=1+F(1,m*m)-(w+1/w)/2
        assert (low>0)==(sigma<1)
    # SU(2) with X=i sigma1 and Y=i sigma2. The exact plaquette is
    # w=2(sin^2(a)-sin^2(z))^2. Rational unit-circle parametrization
    # gives a sharp curvature transition at m |sin a|=1/2.
    for p in (F(1,5*m), F(1,3*m)):
        sine=2*p/(1+p*p)
        total=F(2,m*m)-8*sine*sine
        assert (total<0)==(m*sine>F(1,2))


def reciprocal(n):
    q=[[F(n*n+1),F(1)],[F(2),F(n+2)]]
    z=sum(map(sum,q))
    q=[[v/z for v in row] for row in q]
    for x,y in product(range(2),repeat=2):
        lhs=sum(q[x][j]*q[i][y]/(q[x][y]*q[i][j])*q[i][j]
                for i,j in product(range(2),repeat=2))
        rhs=sum(q[x])*sum(row[y] for row in q)/q[x][y]
        assert lhs==rhs
        wrong=sum(q[x][j]*q[i][y]/(q[x][y]*q[i][j])*sum(q[i])*sum(row[j] for row in q)
                  for i,j in product(range(2),repeat=2))
        assert wrong!=rhs


if __name__=="__main__":
    nonflat=sum(hodge(j) for j in range(10))
    assert nonflat>=9
    for n in range(1,51):
        analytic_controls(n)
        reciprocal(n)
    print(nonflat,"nonzero Hodge commutators, 4050 tangent, 50 entropy/Schur and 200 reciprocal tests passed")
    print("100 weighted ellipticity and 100 SU(2) curvature checks passed")
    print("Rejected reversed covariance sign, independent marginals, excessive weights and missing constants")

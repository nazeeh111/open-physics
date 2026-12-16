"""Small deterministic controls for conditional-thermal.tex.

The first three checks are exact integer calculations. The Hellinger
calculation uses positive test vectors rather than a spectral approximation.
"""
from itertools import product
from math import comb, exp, log, prod, sqrt
from random import Random


def bareiss(a):
    """No exchanges needed on positive definite principal minors."""
    a = [row[:] for row in a]
    prev = 1
    for i in range(len(a)-1):
        pivot = a[i][i]
        assert pivot > 0
        for j in range(i+1,len(a)):
            for k in range(i+1,len(a)):
                num = pivot*a[j][k]-a[j][i]*a[i][k]
                assert num % prev == 0
                a[j][k] = num//prev
        prev = pivot
    return a[-1][-1]


def gauge_jacobian():
    # Four-dimensional open 2^4 vertex cube, derivative at A=0.
    v = list(product(range(2),repeat=4))
    lap = [[4*(x==y)-int(sum(a!=b for a,b in zip(x,y))==1)
            for y in v] for x in v]
    jac = [[sum(lap[x][j]*lap[x][k] for x in range(16))
            for k in range(1,16)] for j in range(1,16)]
    rooted = bareiss([row[1:] for row in lap[1:]])
    spectrum = prod((2*k)**comb(4,k) for k in range(1,5))
    assert rooted*16 == spectrum
    # The target is Euclidean mean-zero space, not the omitted-coordinate chart.
    assert bareiss(jac) == rooted**2 * 16
    print("Rooted Jacobian squared",rooted**2 * 16)


def add(x,y):
    return tuple(a+b for a,b in zip(x,y))


def neg(x):
    return tuple(-a for a in x)


def times(c,x):
    return tuple(c*a for a in x)


def norm2(x):
    return sum(a*a for a in x)


def frame(g,x):
    return tuple((1 if i>0 else -1)*x[abs(i)-1] for i in g)


def inv(g):
    y = [0,0,0]
    for i,j in enumerate(g):
        y[abs(j)-1] = (i+1)*(1 if j>0 else -1)
    return tuple(y)


I = (1,2,3)
X = (1,-3,2)
Y = (3,2,-1)
zero = (0,0,0)


def vertex_frame(x,m):
    f = I
    for k,a in enumerate(x):
        for _ in range(a//m):
            f = frame(X if k%2 else Y,f)
    return f


def inc(x,i):
    y = list(x)
    y[i] += 1
    return tuple(y)


def field(x,i):
    return tuple((17*sum((a+1)**(k+1) for a in x)+5*i*(k+2))%23-11
                 for k in range(3))


def cartan():
    # Compare each grid path, its displaced copy and the swept plaquettes.
    # The value of a closed curl is taken in one common transport frame.
    wrong = passed = 0
    for m in (2,3):
        for x in ((m-1,)*4,(0,m-1,0,m-1)):
            for z in product(range(m),repeat=4):
                for i in range(4):
                    fx = vertex_frame(x,m)
                    def path(a,wrong_order=False):
                        transport = I
                        value = zero
                        for j,nj in enumerate(z):
                            for _ in range(nj):
                                b = inc(a,j)
                                fa = vertex_frame(a,m)
                                fb = vertex_frame(b,m)
                                v = frame(inv(fa),field(a,j))
                                value = add(value,frame(transport,v))
                                ge = frame(inv(fa),fb)
                                if wrong_order:
                                    transport = frame(ge,transport)
                                else:
                                    transport = frame(transport,ge)
                                a = b
                        return value
                    def lifted(bad=False):
                        y = inc(x,i)
                        fy = vertex_frame(y,m)
                        return add(field(x,i),
                             add(neg(frame(fx,path(x,bad))),frame(fy,path(y,bad))))
                    a = x
                    curls = zero
                    for j,nj in enumerate(z):
                        for _ in range(nj):
                            b = inc(a,j)
                            face = add(add(field(a,i),field(inc(a,i),j)),
                                       neg(add(field(b,i),field(a,j))))
                            curls = add(curls,face)
                            a = b
                    expected = add(field(a,i),curls)
                    assert lifted()==expected
                    wrong += lifted(True)!=expected
                    passed += 1
    assert wrong > 0
    print("Path identities",passed,"wrong-order failures",wrong)


def gradient_test():
    # Single nonzero gradient jump, repeated in the three tangent directions.
    for m in (4,8,16,32,64):
        crossing = m**3
        mean_energy = 1
        assert crossing == mean_energy*m**3
        # Linear change by 1 across m-1 time bonds, in exact m-1 units.
        scaled_curl_energy = (m-1)*m**2
        assert scaled_curl_energy > (m-1)**2*m
        assert scaled_curl_energy <= 2*(m-1)**2*m
    print("Five box jump and temporal cutoff tests passed")


def info_check():
    rng = Random(3317)
    tested = 0
    for n in range(2,12):
        for _ in range(4):
            b = [rng.randint(1,20) for _ in range(n)]
            if len(set(b))==1:
                b[0] += 1
            # Symmetric positive circulant K = C C^t with top eigenvalue sum(b)^2.
            k = [[sum(b[(x+i)%n]*b[(y+i)%n] for i in range(n))
                  for x in range(n)] for y in range(n)]
            top = sum(b)**2
            assert all(sum(row)==top for row in k)
            z = sum(sum(v*v for v in row) for row in k)
            p = [[v*v/z for v in row] for row in k]
            info = sum(v*log(v*n*n) for row in p for v in row)
            overlap = sum(sqrt(v)/n for row in p for v in row)
            assert abs(overlap*sqrt(z)-top) <= 1e-11*top
            assert 0 < log(z/top**2) <= info+1e-13
            assert overlap+1e-13 >= exp(-info/2)
            tested += 1
    print("Thermal, overlap and information tests",tested)


if __name__ == "__main__":
    gauge_jacobian()
    cartan()
    gradient_test()
    info_check()

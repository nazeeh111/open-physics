"""Exact checks of the depolarizing parameters, rate claims and seed data.

Run with Python 3.10 or later. No third-party packages are needed. The
large-length argument uses analytic bounds, never a 10^16-qubit matrix.
"""
from fractions import Fraction as Q
from math import comb

if not __debug__:
    raise RuntimeError("Run this file with assertions enabled.")


t = Q(10127, 15000)
q, r = (1-t)/2, (1+t)/2
assert q == Q(4873, 30000) and 3*(1-t)/4 == Q(4873, 20000)


def log_interval(x, terms=55):
    """Enclose ln(x) with the odd atanh series and a geometric tail."""
    assert x > 0
    z = (x-1)/(x+1)
    value = sum(2*z**j/j for j in range(1, 2*terms, 2))
    err = 2*abs(z)**(2*terms+1)/((2*terms+1)*(1-z*z))
    return value-err, value+err


def rates():
    lo, hi = log_interval(r/q)
    D = t*lo
    assert Q(".5536880") < D/2 <= t*hi/2 < Q(".5536881")
    bounds = [(Q(1), Q(0), Q(".4403803"), Q(".3065714")),
              (t, Q(".0864693"), Q(".3147803"), Q(".2862526"))]
    for w, f, z, target in bounds:
        # Any test vector (f,1) and any z in (0,1] give a lower bound.
        u, v = (1+w*w)/4, (1-w*w)/4
        def B(x):
            return u*(1+x*x)+2*v*x
        lam_lo = B(f)/(r*f*f+q)
        C = log_interval(lam_lo)[0]+2*q*log_interval(z)[0]-log_interval(B(z))[1]
        assert C*D/(2*(C+D)) > target
        # Upper bound by a rational eigenvalue bracket and the tangent at ln(z).
        lam_hi = lam_lo + Q(1, 10**10)
        assert lam_hi*r >= u and lam_hi*q >= u
        assert (lam_hi*r-u)*(lam_hi*q-u) >= v*v
        # Concavity of 2q x - log B(exp(x)) in x. Bracket its maximizer.
        def root_poly(y):
            return r*u*y*y+t*v*y-q*u
        dz = Q(1, 10**6)
        assert root_poly(z-dz) < 0 < root_poly(z+dz)
        deriv = 2*q - z*(2*u*z+2*v)/B(z)
        C_hi = (log_interval(lam_hi)[1]+2*q*log_interval(z)[1]
                -log_interval(B(z))[0]+abs(deriv)*dz/(z-dz))
        assert C_hi > C > 0
        Dh = t*hi
        assert C_hi*Dh/(2*(C_hi+Dh)) < target+Q(1, 10**7)
        # The common trial z=q/r and f=(z,1) must cancel exactly.
        x = q/r
        assert r*x*x+q == x
        print(f"w={w}. Equal-order limit strictly between "
              f"{float(target):.7f} and {float(target+Q(1,10**7)):.7f}.")
    print("D/2 strictly between 0.5536880 and 0.5536881.")


def positive_definite(matrix):
    """Exact elimination by positive scalar Schur pivots."""
    while matrix:
        n = len(matrix)
        assert all(matrix[i][j] == matrix[j][i] for i in range(n) for j in range(n))
        a = matrix[0][0]
        if a <= 0:
            return False
        matrix = [[matrix[i][j]-matrix[i][0]*matrix[0][j]/a
                   for j in range(1,n)] for i in range(1,n)]
    return True


def majorant():
    K, eta = Q(2400), Q(1,100)
    def make(fn):
        return [[Q(fn(i,j)) for j in range(4)] for i in range(4)]
    def sign(i,j):
        return -1 if i and j and i != j else 1
    H = make(lambda i,j: t**(int(i != j)-int(i != 0)-int(j != 0)))
    P = make(lambda i,j: K+12 if i == j == 0 else -4 if i*j == 0
             else Q(1,3)+(1+eta if i == j else 0))
    Delta = make(lambda i,j: -K if i == j == 0 else int(sign(i,j) == -1))
    for s in (-1,1):
        assert positive_definite(make(lambda i,j: P[i][j]+s*Delta[i][j]))
    assert positive_definite(make(lambda i,j: sign(i,j)*P[i][j]))
    assert make(lambda i,j: sign(i,j)*Delta[i][j]) == make(
        lambda i,j: -2*K*int(i == j == 0)-Delta[i][j])
    R = sum(H[i][j]*P[i][j] for i in range(4) for j in range(4))
    Rt = sum(sign(i,j)*H[i][j]*P[i][j] for i in range(4) for j in range(4))
    assert Rt <= R < K
    assert K-R == Q(1547196,7888933)
    # Without regularization P-Delta is no longer positive definite.
    assert not positive_definite(make(
        lambda i,j: P[i][j]-Delta[i][j]-eta*int(i == j != 0)))
    print(f"Two-disk gap {K-R}. Reflection and Schur signs verified.")


def add(a, b):
    result = a.copy()
    for index, v in b.items():
        result[index] = result.get(index, Q(0))+v
    return {i: x for i,x in result.items() if x}


def multiply(a, b):
    c = {}
    for (i,j), x in a.items():
        c = add(c, {(i+u,j+v): x*y for (u,v),y in b.items()})
    return c


def reflect(f):
    A = {(0,0):Q(-4,3), (1,0):Q(-1,3), (0,1):Q(4,3)}
    B = {(0,0):Q(2,3), (1,0):Q(2,3), (0,1):Q(1,3)}
    result = {}
    for (i,j), coefficient in f.items():
        m = {(0,0):coefficient}
        for _ in range(i):
            m = multiply(m,A)
        for _ in range(j):
            m = multiply(m,B)
        result = add(result,m)
    return result


def degree_four():
    def monomial(index):
        a = (t**-2+2/t-3)/3
        b = (t**-2-1/t)/3
        return a**(index//10)*b**(index%10)
    cols = [30,40,11,10,22,21]
    active = [10,2,3,21,13,31]
    rows = {}
    for d in range(1,5):
        for i in range(d+1):
            m = (i,d-i)
            rows[10*i+d-i] = {10*u+v: x for (u,v),x in reflect({m:Q(1)}).items()}
    assert len(rows)==14
    rhs = {m: monomial(m)+sum(v*monomial(i) for i,v in row.items())
           for m,row in rows.items()}
    mat = [[rows[m].get(j,Q(0)) for j in cols]+[rhs[m]] for m in active]
    for j in range(6):
        k = next(i for i in range(j,6) if mat[i][j])
        mat[j], mat[k] = mat[k], mat[j]
        mat[j] = [v/mat[j][j] for v in mat[j]]
        for i in range(6):
            if i != j:
                mat[i] = [x-mat[i][j]*y for x,y in zip(mat[i],mat[j])]
    z = {j: row[-1] for j,row in zip(cols,mat)}
    assert min(z.values())>0
    for m,row in rows.items():
        diff = rhs[m]-sum(z[j]*row.get(j,Q(0)) for j in cols)
        assert diff >= 0 and (diff == 0) == (m in active)
    print("Degree four. Six pivots and all 14 moment pairs verified.")


def degree_five():
    data = {10:2940880,2:741900,21:48240,13:79020,22:303840,
            5:69902,14:81655,32:129280,41:16160,23:47820}
    f = {divmod(m,10): Q(x) for m,x in data.items()}
    g = reflect(f)
    assert reflect(g) == f and g[0,0] == -3414672
    assert all(c >= 0 for (i,j),c in g.items() if i+j)
    total = add(f,g)
    a = (t**-2+2/t-3)/3
    b = (t**-2-1/t)/3
    value = sum(c*a**i*b**j for (i,j),c in total.items())
    factor = sum(c*4**i*Q(2,3)**j for (i,j),c in total.items() if i+j)
    assert value < -9700 and factor < 51_000_000
    n = 10**16
    assert 2*(t**-10-1)<100
    assert (2000*factor)**2 < 1021**2*(n-10)
    assert (2000*51_000_000)**2 < 1021**2*(n-10)
    # A smaller length need not meet this same sufficient estimate.
    assert (2000*factor)**2 > value**2*(10**13-10)
    print(f"Degree five. Exact value {value}. Error multiplier {factor}.")
    print("At n=10^16 the error is below 1021 and the value below -9700.")


def fixed_degree():
    for n in (10,20,40,80):
        prob = [comb(n,k)*q**k*r**(n-k) for k in range(n+1)]
        assert sum(prob) == 1
        # Check all first and second moments against direct Krawtchouk sums.
        for s in (1,2,3):
            def word(k):
                return sum((-1)**j*comb(k,j)*comb(n-k,s-j)
                           for j in range(s+1))
            u = [word(k) for k in range(n+1)]
            mean = sum(x*p for x,p in zip(u,prob))
            second = sum(x*x*p for x,p in zip(u,prob))
            ratio = sum(Q(comb(s,j)*comb(n-s,s-j),comb(n,s))*t**(-2*j)
                        for j in range(s+1))
            assert mean == t**s*comb(n,s) and second == mean**2*ratio
            assert min(x*x for x in u) <= comb(n,s)
        # A centered tenth moment should be positive and bounded at scale n^-5.
        m10 = sum(p*(1-Q(2*k,n)-t)**10 for k,p in enumerate(prob))
        assert 0 < m10*n**5 < 1000
    print("Degree-one to degree-three flag moment identities verified.")


if __name__ == "__main__":
    rates()
    majorant()
    degree_four()
    degree_five()
    fixed_degree()
    print("All rational checks passed.")

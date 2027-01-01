"""Exact arithmetic checks for excision.tex. Run with python3 -B check.py."""
from fractions import Fraction as F
from itertools import permutations, product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def atan_bounds(x, n=10):
    # x in (0,1) and n even. The alternating tail starts positively.
    assert 0 < x < 1 and n % 2 == 0
    z = sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(n))
    return z, z+x**(2*n+1)/(2*n+1)


def log_upper(k, n=20):
    x = F(k-1,k+1)
    return 2*(sum(x**(2*i+1)/(2*i+1) for i in range(n))
              + x**(2*n+1)/((2*n+1)*(1-x*x)))


def constants():
    l5, h5 = atan_bounds(F(1,5))
    l239, h239 = atan_bounds(F(1,239))
    pi_low, pi_hi = F(3141,1000), F(22,7)
    assert pi_low < 16*l5-4*h239 < 16*h5-4*l239 < pi_hi
    unit_area = F(4835,1000)
    root3, root2 = F(17321,10000), F(126,100)
    assert root3**2 > 3 and root2**3 > 2
    k = F(266,100)
    assert (6+12*root3)*root2**2/16 < k and unit_area**3 < 36*pi_low
    C0 = F(1,3)+F(9,10)*(pi_hi/4-F(2,3))+F(3,5)*(F(2,3)-3*pi_hi/16)
    C1 = F(3,4)*(F(3,8)*pi_hi/4+F(1,12))
    assert C0 == F(2,15)+9*pi_hi/80 == F(409,840)
    assert C1 == F(1,16)+9*pi_hi/128 == F(127,448)
    t = 1-F(1,10**6)
    eta = 1-F(1,10**4)-2*t/3
    regular = eta*unit_area - k*t*(C0+F(2,5)*C1)
    assert eta == F(333234,10**6)
    assert regular > F(1,80) and eta*unit_area/3 > F(1,2)
    a0_upper = (F(1,3)+log_upper(3)/2-pi_low/(6*root3)
                + (F(1,18)+log_upper(4)/27)/12)
    assert a0_upper < F(59,100)
    d,epsilon = F(1,128),F(1,4096)
    almost_ball = (unit_area/3*(1-epsilon-epsilon/(3*d))
                   - k*F(59,100)*((1+d)**4-1)/(4*d))
    assert almost_ball > F(1,160)
    assert F(25,18)-F(7,1280) > F(4,3)*F(101,100)**3
    assert 2*eta > F(66,100) > t*a0_upper
    assert 3*eta/2 > t*C0 and F(8,15)*8-4 == F(4,15)
    assert F(4,3)*pi_hi*F(4,7)**3 < 1  # k = 21/8 and R = 4/7.
    print("Lower bound times 10^6 for slope test", regular*10**6//1)
    print("Lower bound times 10^6 for near-ball test", almost_ball*10**6//1)
    print("Upper bound times 10^6 for radial kernel integral",
          -((-a0_upper*10**6)//1))


def minus(a,b):
    return tuple(x-y for x,y in zip(a,b))


def mul(t,v):
    return tuple(t*x for x in v)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def square(v):
    return dot(v,v)


def cross(v,w):
    a,b,c = v
    x,y,z = w
    return b*z-c*y, c*x-a*z, a*y-b*x


def bcc():
    # Conventional lattice side 4. Distances and areas enter only via
    # squares or scalar triple products, so no rounded roots are needed.
    sites = [(s*a,t*b,u*c) for (a,b,c) in set(permutations((1,0,0)))
             for s,t,u in product((-1,1),repeat=3)]
    planes = {n:2 for n in sites}
    planes.update({n:3 for n in product((-1,1),repeat=3)})
    vertices = {tuple(a*b for a,b in zip(p,s)) for p in permutations((2,1,0))
                for s in product((-1,1),repeat=3)}
    assert (len(planes),len(vertices)) == (14,24)
    assert all(all(dot(n,v) <= d for n,d in planes.items()) for v in vertices)
    assert all(sum(dot(n,v)==d for n,d in planes.items())==3 for v in vertices)
    pyramids = {4:F(0),6:F(0)}
    moment = F(0)
    for n,d in planes.items():
        face = [v for v in vertices if dot(n,v)==d]
        m = len(face)
        assert m == (4 if d==2 else 6)
        center = mul(F(d,square(n)),n)
        dsq = square(center)
        for v in face:
            edges = [w for w in face if square(minus(v,w))==2]
            assert len(edges)==2
            for w in edges:
                if v >= w:
                    continue
                a,b = minus(v,center),minus(w,center)
                # Triangle and apex define one tetrahedron of the cell.
                volume = abs(dot(center,cross(v,w)))/6
                avg = (square(a)+square(b)+dot(a,b))/(6*dsq)
                assert avg == (F(1,12) if d==2 else F(5,18))
                pyramids[m] += volume
                moment += avg*volume
    assert pyramids == {4:8,6:24} and moment/32 == F(11,48)
    print("BCC lattice vertices and faces",len(vertices),len(planes),
          "slope",moment/32)


def transport():
    # Independent matrix cofactor via cross products in the radial frame.
    count = 0
    for j in range(1,50):
        lam = F(j,50)
        delta = 1-lam**3
        A = (1/lam-1-delta/3
             + max(0,2*lam-1-lam**3)**2/(4*lam**2*(1+lam**3)))
        assert A > 0
        for h in (F(0),F(1,6),F(-1,2),F(1),F(5,2)):
            a = (F(1),h,2*h)
            columns = []
            for index in range(3):
                col = [F(0)]*3
                col[index] = lam
                col[0] += delta*a[index]/lam**2
                columns.append(tuple(col))
            cof = [cross(columns[(i+1)%3],columns[(i+2)%3]) for i in range(3)]
            assert dot(columns[0],cof[0]) == 1
            for i in range(-10,11):
                q = F(i,10)
                normal = ((1-q*q)/(1+q*q),2*q/(1+q*q),F(0))
                assert square(normal) == 1
                w = mul(normal[0],a)
                jac = tuple(dot(row,normal) for row in zip(*cof))
                assert jac == mul(1/lam,minus(normal,mul(delta,w)))
                linear = delta*(F(1,3)-dot(normal,w))
                if delta <= F(1,2):
                    tol = 4*square(a)*delta**2
                    assert max(0,1+linear-tol)**2 <= square(jac) <= (1+linear+tol)**2
                if not h:
                    assert 1+linear+A >= 0 and square(jac) <= (1+linear+A)**2
                count += 1
    print("Exact transport and cofactor samples",count)


def modes():
    # The identities after clearing denominators have degree at most six.
    # Seven distinct evaluation points establish the polynomials identically.
    for d in range(1,8):
        eig = d*(d-1)
        r = d*d*(d+1)**2
        q = eig*(d+1)**2
        t = eig*(eig-1)+2*d*eig+2*d*d
        S = r+2*q+t
        assert t == d**4+d
        assert S == d*(d+1)*(4*d*d-1)
        assert r+q-t == d*(d+1)*(d*d+2*d-2)
        assert (r+q-t)*(2*d+1)-2*S == d*d*(d+1)*(2*d+1)*(d-2)
    print("Harmonic polynomial identities verified")


if __name__ == "__main__":
    constants()
    bcc()
    transport()
    modes()

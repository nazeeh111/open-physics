"""Exact checks for the adjoint Laplacian and the differential of plaquette holonomy."""
from fractions import Fraction
from itertools import product


def multiply(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g, a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e


def conjugate(x):
    return x[0], -x[1], -x[2], -x[3]


def norm(x):
    return sum(v*v for v in x)


def defect(x, y):
    p = multiply(multiply(x, y), multiply(conjugate(x), conjugate(y)))
    return 1-Fraction(p[0], norm(x)*norm(y))


def face_check():
    n = 0
    for k, j in product(range(1, 21), range(-10, 11)):
        # t and s have tangents 1/k and j/7. Quaternion weights need no square roots.
        u = multiply((k, 1, 0, 0), (7, j, 0, 0))
        v = multiply((k, 0, 1, 0), (7, 0, -j, 0))
        z = Fraction(1, 1+k*k)
        w = Fraction(j*j, 49+j*j)
        assert defect(u, v) == 2*(z-w)**2
        a = Fraction(u[1]**2, norm(u))
        b = Fraction(v[2]**2, norm(v))
        assert defect(multiply(u, u), v)-defect(u, multiply(v, v)) == 8*a*b*(b-a)
        n += 1
    return n


def principal_minors(entries):
    # The two nonzero off-diagonal entries are pure imaginary in positions 13 and 23.
    a, b, c, h, j = entries
    return a, a*b, a*b*c-b*h*h-a*j*j


def fourier_check():
    trials = 0
    failures = 0
    for k in range(1, 25):
        d, u, v = 1+k*k, k*k-1, 2*k
        tr = Fraction(0)
        cs = ((1, 0), (0, 1), (-1, 0), (0, -1))
        for (x, y), (g, h), (r, _), (s, _) in product(cs, repeat=4):
            c = (8-2*r-2*s)*d
            a, b, c = c-2*x*d-2*g*u, c-2*x*u-2*g*d, c-2*(x+g)*u
            i13, i23 = -2*h*v, 2*y*v
            # Test L >= (7/8)z, z=1/d
            assert min(principal_minors((8*a-7, 8*b-7, 8*c-7, 8*i13, 8*i23))) > 0
            q = 8-2*(x+g+r+s)
            assert min(principal_minors((142*a-7*q*d, 142*b-7*q*d, 142*c-7*q*d,
                                          142*i13, 142*i23))) > 0
            det = principal_minors((a, b, c, i13, i23))[-1]
            tr += Fraction(d*(a*b+b*c+a*c-i13*i13-i23*i23), det)
            trials += 1
        # Here z=1/d and beta=d^2, as in the curvature test.
        ratio = 2+8*tr/256-4*d
        if ratio < 0:
            failures += 1
        if k == 4:
            assert ratio < 0
            print("n=4, beta=289, z=1/17, exact pointwise upper bound", ratio)
    return trials, failures


def edge_identity_check():
    trials = 0
    for k, x, y, h, j in product(range(1, 6), range(3), range(3), range(1, 5), range(1, 5)):
        q = k, 1, 1, 2
        u = (0, 1, x-1, 3)
        v = (0, 2, y-2, -1)
        w = multiply(multiply(q, v), conjugate(q))
        a = tuple(t*norm(q) for t in u)
        left = sum((h*p-j*r)**2 - (p-r)*(h*h*p-j*j*r) for p,r in zip(a,w))
        right = (h-j)**2 * sum(p*r for p,r in zip(a,w))
        assert left == right
        trials += 1
    return trials


ZERO = (0, 0, 0, 0)
ONE = (1, 0, 0, 0)


def add(x, y):
    return tuple(a+b for a,b in zip(x,y))


def minus(x, y):
    return tuple(a-b for a,b in zip(x,y))


def scale(c, x):
    return tuple(c*a for a in x)


def dot(x, y):
    return sum(a*b for a,b in zip(x,y))


def ad(q, x):
    # Numerator for Ad(q/|q|)x, with denominator norm(q).
    return multiply(multiply(q, x), conjugate(q))


def edge(q, x):
    return q, multiply(x,q)


def backward(pair):
    return conjugate(pair[0]), conjugate(pair[1])


def corners(edges):
    # Same squared norm D for all quaternion numerators in each cycle.
    d = norm(edges[0][0])
    p = d**4
    assert all(norm(q) == d and dot(q, dq) == 0 for q, dq in edges)
    values = []
    for i in range(4):
        h, dh = ONE, ZERO
        for u, du in edges[i:]+edges[:i]:
            h, dh = multiply(h,u), add(multiply(dh,u), multiply(h,du))
        k = multiply(dh,conjugate(h))
        assert norm(h) == p and k[0] == 0
        values.append((h,k))
    for i, (q,dq) in enumerate(edges):
        h, k = values[i]
        z = multiply(dq, conjugate(q))
        next_k = values[(i+1)%4][1]
        assert minus(scale(p,z), ad(h,z)) == minus(scale(d,k), ad(q,next_k))
    return values


def background_corners():
    count = 0
    for k in range(1,25):
        d = k*k+1
        x = edge((k,1,0,0), (0,1,0,0))
        y = edge((k,0,1,0), (0,0,-1,0))
        for h, v in corners([x,y,backward(x),backward(y)]):
            assert h[0] == d*d-2 and norm(v) == 8*d**6
            count += 1
    return count


def lattice_checks(n, dim):
    # An exact torus example with an independently varied color on each edge.
    directions = range(dim)
    vertices = list(product(range(n), repeat=dim))
    state = 103
    def integer():
        nonlocal state
        state = (state*48271)%2147483647
        return state

    def step(x,i,s=1):
        return x[:i]+((x[i]+s)%n,)+x[i+1:]

    links = {}
    for x in vertices:
        for i in directions:
            y = [1,2,2,4]
            k = integer()%4
            q = tuple(t*(1-2*(integer()%2)) for t in y[k:]+y[:k])
            v = (0,)+(tuple(integer()%9-4 for _ in range(3)))
            links[x,i] = (q, v)
    d = 25
    energy = div = rough = correction = faces = 0
    for x in vertices:
        divergence = ZERO
        for i in directions:
            qi, vi = links[x,i]
            qm, vm = links[step(x,i,-1),i]
            divergence = add(divergence,minus(ad(conjugate(qm),vm),scale(d,vi)))
            for j in directions:
                qj,vj = links[x,j]
                qji,vji = links[step(x,i),j]
                qij,vij = links[step(x,j),i]
                rough += norm(minus(ad(qi,vji),scale(d,vj)))
                if i == j:
                    continue
                z = step(step(x,i),j,-1)
                left = multiply(qi,conjugate(links[z,j][0]))
                right = multiply(conjugate(links[step(x,j,-1),j][0]),
                                 links[step(x,j,-1),i][0])
                vz = links[z,j][1]
                bracket = minus(ad(left,vz),ad(right,vz))
                hz = multiply(conjugate(left),right)
                assert norm(minus(scale(d**4,vz),ad(hz,vz))) == d**4*norm(bracket)
                correction += dot(vi,bracket)
                if i > j:
                    continue
                forward = add(scale(d,vi),ad(qi,vji))
                reverse = add(scale(d,vj),ad(qj,vij))
                energy += norm(minus(forward,reverse))
                cycle = [edge(qi,vi), edge(qji,vji), backward(edge(qij,vij)),
                         backward(edge(qj,vj))]
                h,k = corners(cycle)[0]
                assert scale(d,k) == minus(scale(d**4,forward),ad(h,reverse))
                faces += 1
        div += norm(divergence)
    assert energy+div == rough+correction
    assert correction != 0, "the sign control would be ineffective"
    return faces


if __name__ == "__main__":
    print("Face and rectangle identities", face_check())
    print("Weighted edge identities", edge_identity_check())
    print("Constant-field corner derivatives", background_corners())
    counts = [lattice_checks(5, dim) for dim in (2,3,4)]
    print("Nonconstant fields, faces and corner derivatives", counts, 4*sum(counts))
    print("Fourier checks and negative curvature bounds", fourier_check())

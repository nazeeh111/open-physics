"""Arithmetic and optional pinned source checks for investigations/stress-flow.md.

The Wick check with widely separated pairs runs the full unexpanded Gaussian
contractions of (34) against the separately calculated coefficients (35)-(36).
It drops universal pi powers in both calculations. The script builds no Lean.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import re


def kronecker(i, j):
    return int(i == j)


def maxwell():
    # Matrices I = id-2 nn^t for n=(e1 +/- e2)/sqrt(2) are integral.
    axes = range(4)
    pairs = list(combinations(axes, 2))

    def reflection(sign, i, j):
        n = (0, 1, sign, 0)
        return kronecker(i, j) - n[i] * n[j]

    def kernel(sign, a, b, c, d):
        return (reflection(sign, a, c)*reflection(sign, b, d)
                - reflection(sign, a, d)*reflection(sign, b, c))

    def curvature(a, b, x):
        if a == b:
            return 0
        return x[pairs.index((a, b))] if a < b else -curvature(b, a, x)

    # A basis for symmetric quadratics evaluated on singletons and pairs.
    for i, j in combinations_with_replacement(range(6), 2):
        x = [int(k in (i, j)) for k in range(6)]
        def single(sign):
            return 4*sum(x[k]*x[l]*kernel(sign, *p, *q)
                         for k,p in enumerate(pairs) for l,q in enumerate(pairs))
        target = -sum(curvature(1,k,x)*curvature(2,k,x) for k in axes)
        assert single(1)-single(-1) == 16*target
    for sign in (-1, 1):
        assert 2*sum(kernel(sign, *p, *q)**2 for p,q in product(pairs, repeat=2)) == 12
    assert 16 * F(3,12) == 4
    selected = [p for p in combinations_with_replacement(pairs,2)
                if all(s[p[0][0]]*s[p[0][1]]*s[p[1][0]]*s[p[1][1]] == s[1]*s[2]
                       for s in product((-1,1),repeat=4))]
    assert selected == [((0,1),(0,2)), ((1,3),(2,3))]
    print("Maxwell single and double contractions, signed projector and factor 4 passed")


def powers():
    # Positive coefficients of y^k for Y(2E)-G(E), after dropping k/(4*pi^2).
    # Put x=3+4y. The two columns are checked as identities for polynomials of degree 2.
    for y in map(F, (0,1,2,3)):
        x = 3+4*y
        assert x*x-5*y*(1+y) == 9+19*y+11*y*y
        assert (F(1,2)+x/3+2*x*x/45-(5*y+2*y*y)/9
                == F(19,10)+F(83,45)*y+F(22,45)*y*y)
    assert 2**5 * F(1,15) > F(1,3)
    # Representative exponents close to the lower allowed endpoints.
    for p in (2, 10, 100, 1000):
        eta = F(1,p)
        alpha = F(1,2)+eta/10
        kappa = 1+eta/10
        loss = eta/10
        assert (2-loss)*alpha+3 > 4
        assert (12-3-loss)*alpha > 4
        assert alpha*kappa < F(1,2)+eta/3
        assert F(2,3)*(F(1,2)+eta) == F(1,3)+2*eta/3
    assert 4-8*(1-F(3,4)) == 2
    print("shell doubling and power balances at the 1/2 and 1/3 endpoints passed")


def scalar_algebra():
    # Exact timelike commutator coefficients of the two-field example.
    for u,v,b2,eta in product((F(-3),F(1,2)),(F(-1),F(5,2)),(F(1),F(3)),(F(-1),F(2,3))):
        w = 2*v+eta*u
        gu = (u,v,u+v,u-v)
        gv = (v,v-u,u,v+u)
        def dot(x,y):
            return sum(x[i]*y[i]*(1 if i == 0 else -1) for i in range(4))
        gw = tuple(2*t+eta*s for t,s in zip(gv,gu))
        theta = b2*(v*v+eta*u*v)-2*eta*dot(gu,gv)
        derivative_v = b2*w
        derivative_gv = tuple(-2*eta*x for x in gu)
        a = derivative_v**2+b2*dot(derivative_gv,derivative_gv)/4
        assert a == b2**2*w*w+eta**2*b2*dot(gu,gu)
        assert (4*b2**2*w)**2 == 16*b2**4*w*w
        assert theta == b2*(w*w-eta**2*u*u)/4-eta*dot(gu,gw)+eta**2*dot(gu,gu)
        analytic = (theta+eta*dot(gu,gw)-eta**2*dot(gu,gu))/b2
        assert (w*w-4*analytic)/eta**2 == u*u
        wboxw = -2*b2*v*w
        assert (wboxw+b2*w*w)/(eta*b2) == w*u
    # A massless improvement contributes a p1*p2+q1*q2 direction
    # linearly independent of p1*q2+p2*q1.
    rows = []
    for (x,y),(u,v) in [((3,4),(0,0)),((1,0),(0,1))]:
        rows.append((x*y+u*v, x*v+y*u))
    assert rows[0][0]*rows[1][1] != rows[0][1]*rows[1][0]
    print("timelike reconstruction polynomial and independent massless shear amplitudes passed")


def massless_contraction(z, i, j):
    """Massless two-leg contraction without pi^-2, z = first minus second."""
    d = sum(t*t for t in z)
    if i is None and j is None:
        return F(1,4)/d
    if i is None:
        return z[j]/(2*d*d)
    if j is None:
        return -z[i]/(2*d*d)
    return (kronecker(i,j)*d-4*z[i]*z[j])/(2*d**3)


def projected_pair_terms(b2, D, d, B):
    # r^2=2, z=(0,1,sign,0). d=D'/r, B=D''-D'/r.
    for sign in (-1,1):
        z = (F(0), F(1), F(sign), F(0))
        def entries():
            yield (None, None), b2**2*D
            for i in range(4):
                yield (i,None), 2*b2*d*z[i]
                yield (None,i), -2*b2*d*z[i]
                for j in range(4):
                    yield (i,j), -4*(d*kronecker(i,j)+B*z[i]*z[j]/2)
        for indices, amplitude in entries():
            if amplitude:
                yield z, indices, sign*amplitude


def full_wick(T, terms):
    # Two endpoint contractions for each of the two possible matchings.
    total = F(0)
    for (z,ij,a), (w,kl,b) in product(terms, repeat=2):
        for pairing in ((0,1),(1,0)):
            term = a*b
            for i in range(2):
                j = pairing[i]
                distance = tuple(F(T*kronecker(k,0))
                                 +((1-2*i)*z[k]-(1-2*j)*w[k])/2 for k in range(4))
                term *= massless_contraction(distance, ij[i], kl[j])
            total += term
    return total*T**8


def scalar_tail():
    # Evaluate the coefficient basis independently of any quadrature for D.
    # The expansion is homogeneous quadratic in the three amplitudes b^4 D, b^2 d and B.
    worst = F(0)
    for D,d,B in ((1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1),(5,-2,3)):
        b2, D,d,B = map(F,(3,D,d,B))
        A = b2**2 * D / 2 + 4*b2*d
        expected = 2*A*A+(A+4*B)**2
        terms = list(projected_pair_terms(b2,D,d,B))
        lo,hi = [full_wick(T,terms) for T in (512, 8192)]
        err = abs(hi-expected)/expected
        worst = max(worst,err)
        assert err < F(1,100000)
        assert abs(hi-expected) < abs(lo-expected)
    print(f"full massless Wick contractions approach the large-lag formula, max relative error {float(worst):.3g}")


def check_source(base, body):
    match = (r"github.com/yang-mills-group/OpenAI-YM-20261104/blob/"
             r"c1bb5a5566b2bad9d593980d470439f815895317/lean/([^#)]+)#L([0-9]+)-L([0-9]+)")
    refs = set(re.findall(match,body))
    digest = sha256()
    for path,a,b in sorted(refs):
        rows=(base/path).read_bytes().splitlines(keepends=True)
        assert 0 < int(a) <= int(b) <= len(rows), (path,a,b,len(rows))
        digest.update(b"".join(rows[int(a)-1:int(b)]))
    assert len(refs)==20
    assert digest.hexdigest()=="1b339072183e97bb0c3339eef9feef211c45e27136bd6d3356406792e7a408f0"
    manifest = base.parent/"SOURCES.sha256"
    if manifest.is_file():
        table = dict(line.split(None,1)[::-1] for line in manifest.read_text().splitlines() if line)
        for f in {p for p,_,_ in refs}:
            assert table["lean/"+f] == sha256((base/f).read_bytes()).hexdigest(), f
        print("complete cited November files match the local source manifest")
    print(f"{len(refs)} November source ranges match the recorded digest. No Lean build was run.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable exact assertions")
    parser = ArgumentParser()
    parser.add_argument("--source",type=Path)
    args = parser.parse_args()
    maxwell()
    powers()
    scalar_algebra()
    scalar_tail()
    if args.source:
        body=(Path(__file__).resolve().parent.parent/"investigations/stress-flow.md").read_text()
        check_source(args.source,body)

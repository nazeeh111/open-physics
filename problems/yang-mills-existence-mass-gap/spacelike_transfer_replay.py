"""Independent controls for the joint transfer test. Run with python3 -ISB.

The finite system is an algebra test, not a sample of Yang--Mills theory.
Only one spatial coordinate is active. All insertions are allowed to mix
degenerate joint eigenspaces. No data or packages are needed.
"""
from cmath import exp
from itertools import product
import json
import math


def check(ok, why):
    if not ok:
        raise AssertionError(why)


period, h, r, t, rho = 8, 1 / 16, 1 / 4, 1, 1 / 16
width, b = 2 * r, t - r
v0 = period / 2 - width
size = round(period / h)
unit = math.tau / period
# Indices 1,2 and 3,4 are joint degeneracies. The positive frequency
# selected below has raw spatial mode -126 and principal mode +2.
modes = (0, 63, 63, -63, -63, -1)
levels = (0, 1, 1, 4, 4, 6)
E = [n / 4 for n in levels]
G = [e + math.log(sum(math.exp(-period * x) for x in E)) / period for e in E]
ix = range(len(G))
pairs = list(product(ix, repeat=2))
errors = []


def test(a, b_, why, tol=3e-11):
    err = abs(a - b_) / max(abs(a), abs(b_), 1e-12)
    check(err < tol, (why, a, b_, err))
    errors.append(err)


def matrix(fn):
    return [[fn(i, j) for j in ix] for i in ix]


def adj(a):
    return matrix(lambda i, j: a[j][i].conjugate())


def mul(*args):
    result = args[0]
    for a in args[1:]:
        result = matrix(lambda i, j: sum(result[i][k] * a[k][j] for k in ix))
    return result


def trace(a):
    return sum(a[i][i] for i in ix)


def diag(fn):
    return matrix(lambda i, j: fn(i) if i == j else 0)


def heat(v):
    return diag(lambda i: exp(-v * G[i]))


def qnorm(a, q):
    # Even q. Compute the singular-value power sum via ordinary multiplication.
    check(q % 2 == 0 and q > 0, q)
    tr = trace(mul(*([mul(adj(a), a)] * (q // 2))))
    check(tr.real > 0 and abs(tr.imag) < 1e-10 * tr.real, tr)
    return tr.real ** (1 / q)


def principal(k):
    return (k + size // 2) % size - size // 2


def shift(a, x, tau=0):
    u = diag(lambda i: exp(1j * (tau * G[i] - unit * modes[i] * x)))
    return mul(u, a, adj(u))


def gamma(a):
    masses = {}
    for i, j in pairs:
        key = (E[i] - E[j], principal(modes[i] - modes[j]))
        weight = abs(a[i][j]) ** 2 * math.exp(-2*b*G[i] - 2*(v0-b)*G[j])
        masses[key] = masses.get(key, 0) + weight
    return masses


def pair(a, s, x):
    return trace(mul(adj(a), heat(2*b+s), shift(a, x), heat(2*(v0-b)-s)))


def read_mode(a, s, k):
    return sum(pair(a, s, l*h) * exp(1j*unit*k*l*h) for l in range(size)) / size


def trials():
    D = matrix(lambda i, j: complex((7*i+3*j+9) % 17 - 7, (2*i+5*j+1) % 13 - 6) / 25)
    W = matrix(lambda i, j: complex((i+9*j+3) % 7 - 2, (8*i+3*j) % 11 - 5) / 17)
    test(trace(heat(period)), 1, "normalized transfer")
    # A nontrivial unitary in both joint degeneracies.
    def rotation(i, j):
        for m in (1, 3):
            if m <= i <= m+1 and m <= j <= m+1:
                return (1 if i == j else 1j) / math.sqrt(2)
        return int(i == j)
    R = matrix(rotation)
    mu, mu_alt = gamma(D), gamma(mul(R, D, adj(R)))
    for key, val in mu.items():
        test(val, mu_alt[key], "multiplicity invariance")
    pos = [(x, j, w) for (x, j), w in mu.items()]
    for s in (-4*rho, 0, 4*rho):
        for l in range(size):
            value = sum(w * exp(-s*x - 1j*unit*j*l*h) for x, j, w in pos)
            test(pair(D, s, l*h), value, "joint trace")
    # A real polynomial in exp(-h E), tested through its values at lags.
    k, en = 2, 3/4
    coeff = [1.25, -2, 1]
    moments = [read_mode(D, n*h, k) for n in range(2*len(coeff)-1)]
    test(sum(c*d*moments[i+j] for i, c in enumerate(coeff) for j, d in enumerate(coeff)),
         sum(w * sum(c * math.exp(-i*h*x) for i, c in enumerate(coeff)) ** 2
             for x, j, w in pos if j == k), "mode before the polynomial")
    reverse_ratio = abs(read_mode(D, 0, -k) / moments[0])
    check(abs(reverse_ratio - 1) > .2, "spatial sign control is blind")
    # Central difference tests both the sign and the spatial normalization.
    diff = (2*pair(D, 0, 0)-pair(D, 0, h)-pair(D, 0, -h)) / h**2
    test(diff, sum(w * (2*math.sin(h*unit*j/2)/h)**2 for x, j, w in pos), "moment")
    spatial_ratio = diff.real / sum(w * (unit*j)**2 for x, j, w in pos)
    check(4/math.pi**2 <= spatial_ratio <= 1, spatial_ratio)
    # Discrete Fourier inversion for the selected energy and momentum transfer.
    # The frequency torus for time has more slots than all energy differences.
    fD = matrix(lambda i, j: D[i][j] if E[i]-E[j] == en and
                principal(modes[i]-modes[j]) == k else 0)
    ft = matrix(lambda i, j: 0j)
    nt = 17
    for a, l in product(range(nt), range(size)):
        tau, x = math.tau * 4 * a / nt, h*l
        phases = [exp(1j * (tau * G[i] - unit * modes[i] * x)) for i in ix]
        factor = exp(-1j*tau*en + 1j*unit*k*x) / (nt*size)
        for i, j in pairs:
            ft[i][j] += factor * phases[i] * D[i][j] * phases[j].conjugate()
    ft_error = max(abs(ft[i][j]-fD[i][j]) for i, j in pairs)
    check(ft_error < 1e-12, ft_error)
    endpoint = qnorm(mul(fD, heat(v0)), 2) ** 2
    test(endpoint, math.exp(2*b*en)*mu[en, k], "input heat")
    wrong_ratio = qnorm(mul(heat(v0), fD), 2) ** 2 / endpoint
    test(wrong_ratio, math.exp(-2*v0*en), "wrong heat side")
    ratios = []
    d, L = .25, .5
    for u in (.5, 1.5):
        v = period/2-u-width-d-L
        Y = mul(heat(u), adj(fD), heat(d), W, heat(v))
        direct = qnorm(Y, 2)**2
        test(direct, trace(mul(heat(2*v), adj(W), heat(d), fD,
                               heat(2*u), adj(fD), heat(d), W)), "squared trace")
        q = round(period / (u+width))
        th = u/v0
        bound = qnorm(fD, 16)**(1-th) * endpoint**(th/2)
        interp_ratio = qnorm(mul(heat(u), adj(fD)), q) / bound
        holder_ratio = direct / (bound * qnorm(W, 16))**2
        check(max(interp_ratio, holder_ratio) <= 1+1e-12, (interp_ratio, holder_ratio))
        ratios.append([u, interp_ratio, holder_ratio])
        # Two unrelated complex shifts of the *unfiltered* interior marks.
        z, zp = .6+.09j, -.28-.05j
        left = mul(heat(-1j*z), D, heat(1j*z))
        right = mul(heat(-1j*zp), adj(D), heat(1j*zp))
        test(trace(mul(heat(2*v), adj(W), heat(d), left, heat(2*u), right, heat(d), W)),
             trace(mul(heat(2*v), adj(W), heat(d-1j*z), D, heat(2*u+1j*z-1j*zp),
                       adj(D), heat(d+1j*zp), W)), "independent complex times")
    return dict(distinct_atoms=len(mu), raw_mode=-126, principal_mode=k, joint_traces=3*size,
                selected_weight=mu[en, k], reversed_mode_ratio=reverse_ratio,
                difference_to_second_moment=spatial_ratio, inversion_error=ft_error,
                wrong_heat_ratio=wrong_ratio, u_interpolation_holder=ratios,
                relative_checks=len(errors), largest_scaled_error=max(errors))


def failure_controls():
    # For h=2^-n, a unit mass at -pi/h has the same Fourier values as
    # delta_0 on the preceding dyadic grid, but no tight subsequence.
    divergence = []
    for n in (4, 8, 16, 32):
        check(all((j*(2**n)//8) % 2 == 0 for j in range(8)), "coarse grid")
        divergence.append(4 * 2**(2*n))
    # Full-support uniform character law on [0,1] with a zero-rate endpoint.
    slopes = []
    for P in (8, 64, 512, 4096):
        mass = -math.expm1(-P) / P
        slopes.append(-math.log(mass) / P)
    check(all(x > y > 0 for x, y in zip(slopes, slopes[1:])), slopes)
    return dict(non_tight_second_difference=divergence, uniform_mixture_slopes=slopes)


if __name__ == "__main__":
    print(json.dumps(dict(joint=trials(), controls=failure_controls()), indent=2))

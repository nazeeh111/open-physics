"""Integer interval proofs of long contact and observation rank.

Run with Python 3.10 or newer, assertions enabled. The stored centers
give trial points only. The interval test certifies each root. The
optional decimal search never participates in an acceptance decision.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import argparse
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'jets'))
import check as jets
from encounter import invert
from inclinations import setup
from resonance import solve


def initial(v, cfg):
    r = cfg['r']
    assert len(v) == 3*r-int('weights' not in cfg)
    one = v[0]*0+1
    zero = v[0]*0
    eps = one/cfg["inv_eps"]
    eta = one/cfg["inv_eta"]
    L = cfg["inv_delta"]
    signs = [1]+cfg["signs"]
    radii = [one*L, one] + v[r+1:2*r]
    if "weights" in cfg:
        cos = v[2*r:]
        sin = [(one-c*c).sqrt() for c in cos]
        weights = [one*i/cfg["den"] for i in cfg["weights"]]
    else:
        cos, sin = [one]*r, [zero]*r
        weights = [one]+v[2*r:]
    weights[-1] = weights[-1]/L
    m = [one, eps]+[eps*eta*x for x in weights]
    x = [zero]+[b*s*c for b,s,c in zip(radii, signs, [one]+cos)]
    y = [zero]+[(one+eps*h)*s/b.sqrt() for s, b, h in zip(signs, radii, v)]
    z = [zero]+[b*s*c for b,s,c in zip(radii, signs, [zero]+sin)]
    return m, x, y, z


def values(v, cfg, count):
    # The full x,z series have even powers. The y series uses odd powers.
    m, x, y, z = initial(v, cfg)
    pairs = list(combinations(range(len(x)), 2))
    kw = sum(m[i]*m[j]*(y[i]-y[j])*(y[i]-y[j]) for i, j in pairs)/sum(m)
    history = {p: ([], [], [], [], []) for p in pairs}
    F = []
    X, Y, Z = [x], [y], [z]
    zero = x[0]*0
    for n in range(count):
        ax, ay = [zero]*len(m), [zero]*len(m)
        az = [zero]*len(m)
        U = zero
        for i, j in pairs:
            a, b, c, h, p = history[i, j]
            a.append(X[n][i]-X[n][j])
            b.append(Y[n][i]-Y[n][j])
            p.append(Z[n][i]-Z[n][j])
            s = sum(a[k]*a[n-k]+p[k]*p[n-k] for k in range(n+1))
            s += sum(b[k]*b[n-1-k] for k in range(n))
            c.append(s)
            # c = squared length, g = c^(-1/2), h = c^(-3/2).
            # Differentiate g and then use c*h=g for the next h term.
            prod = [c[k]*h[n-k] for k in range(1, n+1)]
            g = -sum(k*v for k, v in enumerate(prod, 1))/(2*n) if n else 1/s.sqrt()
            h.append((g-sum(prod))/c[0])
            U += m[i]*m[j]*g
            fx = sum(a[k]*h[n-k] for k in range(n+1))
            fy = sum(b[k]*h[n-k] for k in range(n+1))
            fz = sum(p[k]*h[n-k] for k in range(n+1))
            az[i] -= m[j]*fz
            az[j] += m[i]*fz
            ax[i] -= m[j]*fx
            ax[j] += m[i]*fx
            ay[i] -= m[j]*fy
            ay[j] += m[i]*fy
        X.append([t/((2*n+2)*(2*n+1)) for t in ax])
        Y.append([t/((2*n+3)*(2*n+2)) for t in ay])
        Z.append([t/((2*n+2)*(2*n+1)) for t in az])
        F.append(U if n else kw-U)
    return F


def line_seed(cfg):
    r = cfg['r']
    signs, w, t, _ = solve(r)
    cfg["signs"] = [signs[j] for j in range(1, r+1)]

    def dec(q):
        return D(q.numerator)/D(q.denominator)

    freq2, radii = D(1), []
    for j in range(1, r):
        shift = dec(t[j])/D(4**(j-1))**(D(1)/3)
        freq2 = 4*freq2+shift/cfg['inv_delta']
        radii.append(freq2**(-D(1)/3))
    weights = [dec(w[j]) for j in range(2, r+1)]
    weights[-1] /= D(4**(r-1))**(D(1)/3)
    return [D(0)]*(r+1)+radii+weights


def space_seed(cfg):
    r = cfg["r"]
    a, c2, F, T, B, _, _, poly = setup(r)
    def dec(q):
        return D(q.numerator)/D(q.denominator)

    c = [None]+[dec(x).sqrt() for x in c2[1:]]
    sign = [0, (-1)**(r-1)]
    w = [None, D(1)]
    K = D(15)/4*sign[1]*c[1]*(5*c[1]*c[1]-4)*poly(1,1)/dec(F[1])
    for j in range(2,r):
        t = K*dec(B[j])/(D(585)/4*a[j]*c[j]**3*poly(j,9*a[j]))
        w.append(abs(t))
        sign.append(1 if t>0 else -1)
    sign.append(1)
    w.append(K*dec(T[r])/(42*D(a[r])**(D(4)/3)*c[r]**2*poly(r,a[r+1])))
    assert min(w[1:]) > 0
    freq2, radii = D(1), []
    for j in range(1,r):
        mult = 42*D(a[j])**(D(4)/3)*c[j]**2*poly(j,a[j+1], j+1)
        alpha = K*dec(T[j])/(mult*w[j])
        freq2 = 4*freq2+alpha/cfg["inv_delta"]
        radii.append(freq2**(-D(1)/3))
    cfg["den"] = 10**56
    cfg["weights"] = [int((t*cfg["den"]).to_integral_value()) for t in w[1:]]
    cfg["signs"] = sign[1:]
    return [D(0)]*(r+1)+radii+c[1:]


def step(cfg, v, n):
    f = values(jets.variables(v), cfg, n)
    approx = invert([a.grad[:n] for a in f])
    delta = [jets.dot(row, [a.value for a in f]) for row in approx]
    return ([x-u for x, u in zip(v, delta)]+v[n:],
            max(abs(x) for x in delta), max(abs(x) for row in approx for x in row))


def find(space, r, l, m, e, prec, out):
    cfg = dict(r=r, inv_delta=10**l, inv_eta=10**m, inv_eps=10**e)
    with localcontext() as ctx:
        ctx.prec = prec
        v = (space_seed if space else line_seed)(cfg)
        for it in range(16):
            v, _, _ = step(cfg, v, r+1)
            v, correction, inv_norm = step(cfg, v, len(v))
            print(it, f'{correction:.3E}', f'{inv_norm:.3E}',
                  [f'{x:.4E}' for x in v[2*r:]], flush=True)
            cfg["center"] = list(map(str, v))
            if correction < D('1e-95'):
                break
        else:
            raise RuntimeError("Newton search did not converge")
        out.write_text(json.dumps(cfg, indent=2)+'\n')
        f = values(v, cfg, len(v)+1)
        order = 2*(len(v)+1)
        print("final", f"{max(map(abs, f[:-1])):.5E}",
              "first change", f"{2*f[-1]/(order*(order-1)):.12E}", flush=True)


def obstruction(J, S):
    n = len(J)
    B = jets.Box
    assert all(len(row)==n for row in J)
    with localcontext() as ctx:
        ctx.prec = 285
        approx = [[D(x.lo+x.hi)/(2*D(S)) for x in row] for row in J]
        inv = [[B.enclose(Q(x)) for x in row] for row in invert(approx)]
    norm = max(sum((jets.dot(row, col)-int(i==j)).magnitude()
                   for j, col in enumerate(zip(*J))) for i, row in enumerate(inv))
    print("rank", n, "inverse residual", f"{D(norm)/S:.9E}", flush=True)
    assert 8*norm < S
    return inv, norm


def physical(v, cfg, block):
    m, x, y, z = initial(v, cfg)
    count = len(x)
    zero = x[0]*0
    if block == "even":
        a = jets.variables(x[1:]+z[2:]+y[1:])
        X = [zero]+a[:count-1]
        Z = [zero, zero]+a[count-1:2*count-3]
        Y = [zero]+a[2*count-3:]
        pos = [(i, zero, k) for i, k in zip(X, Z)]
        vel = [(zero, j, zero) for j in Y]
    elif block == "odd":
        a = jets.variables([zero]*(3*count-5))
        X = [zero,zero]+a[:count-2]
        V = [zero]+a[count-2:2*count-3]
        W = [zero,zero]+a[2*count-3:]
        pos = list(zip(x,X,z))
        vel = list(zip(V,y,W))
    else:
        pos = [(i, zero, k) for i,k in zip(x,z)]
        vel = [(zero, j, zero) for j in y]
    if block in ("even","odd"):
        # The masses are fixed even if the state coordinates vary.
        def const(x):
            return jets.Dual(x,[zero]*len(a))
        m = list(map(const, m))
        def lift(p):
            return [tuple(t if isinstance(t,jets.Dual) else const(t) for t in row) for row in p]
        pos, vel = lift(pos), lift(vel)

    pairs = tuple(combinations(range(count),2))
    d = 2*(len(v)+1)
    hist, U = jets.expand(m, pos, vel, d-2, pairs=pairs)
    def form(p, q):
        return sum(m[i]*m[j]*jets.dot(jets.diff(p[i],p[j]), jets.diff(q[i],q[j]))
                   for i,j in pairs)/sum(m)
    if block == "even":
        return [form(pos,pos),form(vel,vel)-U[0],*U[2::2]]
    if block == "odd":
        return [form(pos,vel),*U[1::2]]

    for i,j in pairs:
        delta = jets.diff(pos[i],pos[j])
        assert jets.dot(delta,delta).lo > 0
    assert all(a.lo > 0 for a in m)
    assert all(m[i].lo > m[i+1].hi for i in range(count-1))
    assert all(a.lo <= 0 <= a.hi for a in U[1:-1])
    h0 = form(vel,vel)-U[0]
    assert h0.lo <= 0 <= h0.hi
    L = sum(m[i]*m[j]*(x[i]-x[j])*(y[i]-y[j]) for i,j in pairs)/sum(m)
    assert L.lo > 0
    # Require a changing squared distance in the plane example too.
    dx = x[1]-x[2]
    dy = y[1]-y[2]
    dz = z[1]-z[2]
    edge = (dy*dy+2*dx*(hist[2][1][0]-hist[2][2][0])
            +2*dz*(hist[2][1][2]-hist[2][2][2]))
    assert edge.lo > 0 or edge.hi < 0
    print("Edge [t^2]", f"{D(edge.lo)/jets.SCALE:.10E}",
          f"{D(edge.hi)/jets.SCALE:.10E}")
    # Oriented volume using the primary and first three satellites.
    det = x[1]*(y[2]*z[3]-z[2]*y[3])-y[1]*(x[2]*z[3]-z[2]*x[3])
    if 'weights' in cfg:
        assert det.lo > 0 or det.hi < 0
        print("Volume determinant derivative", f"{D(det.lo)/jets.SCALE:.12E}", flush=True)
    assert len(hist) == d+1
    return sum(form(hist[k],hist[d-k]) for k in range(d+1)), 2*U[-1]/(d*(d-1))


def prove(path, space, r0, digits, radius_digits, mode="all"):
    cfg = json.loads(path.read_text())
    r = cfg["r"]
    n = 3*r-int(not space)
    assert r == r0 and ("weights" in cfg)==space
    assert type(r) is int and r>=2 and len(cfg["center"]) == n
    assert all(type(cfg[k]) is int and cfg[k]>0 for k in ("inv_delta", "inv_eta", "inv_eps"))
    assert len(cfg["signs"]) == r and all(x in (-1,1) for x in cfg["signs"])
    if space:
        assert type(cfg["den"]) is int and cfg["den"]>0
        assert len(cfg["weights"]) == r and all(type(x) is int and x>0 for x in cfg["weights"])
    old = jets.SCALE
    B = jets.Box
    jets.SCALE = S = 10**digits
    try:
        u = [B.enclose(Q(a)) for a in cfg["center"]]
        assert all(x.lo == x.hi for x in u)
        rad = S//10**radius_digits
        box = [a.widen(rad) for a in u]
        assert rad > 0 and all(t.lo > 0 for t in box[2*r:])
        if space:
            assert all(t.hi < S for t in box[2*r:])
        if mode in ("all", "jet"):
            f0 = values(u, cfg, n)
            J = [a.grad for a in values(jets.variables(box),cfg,n)]
            assert len(J) == len(f0) == n
            inv, slope = obstruction(J, S)
            step = max(jets.dot(row, f0).magnitude() for row in inv)
            print("offset/radius", f"{D(step)/rad:.8E}", flush=True)
            assert 8*step < rad and step*S+slope*rad < rad*S
            direct, virial = physical(box, cfg, "value")
            U = values(box, cfg, n+1)
            assert all(a.lo <= 0 <= a.hi for a in U[:n])
            d = 2*(n+1)
            even = 2*U[-1]/(d*(d-1))
            assert max(direct.lo,virial.lo,even.lo) <= min(direct.hi,virial.hi,even.hi)
            for name, a in [("direct",direct), ("virial",virial), ("even",even)]:
                print(name, d, f"{D(a.lo)/S:.14E}", f"{D(a.hi)/S:.14E}", flush=True)
                assert (a.lo > 0 if (r%2==0)==space else a.hi < 0)
            print("PASS", r+2, "bodies, first change at order", d, flush=True)
        for block in ("odd", "even"):
            if space and mode in ("all", block):
                print("Testing Cartesian", block, "Jacobian", flush=True)
                rows = physical(box, cfg, block)
                assert len(rows) == (n+1 if block=="odd" else n+2)
                obstruction([x.grad for x in rows], S)
                print("PASS", block, flush=True)
    finally:
        jets.SCALE = old

# spatial, r, search exponents for the three small parameters,
# decimal search precision, verification grid exponent and box exponent
CASES = {
    "line6": (False, 4, 4, 26, 30, 245, 360, 112),
    "line6wide": (False, 4, 8, 47, 55, 240, 440, 106),
    "line7": (False, 5, 8, 55, 60, 310, 560, 165),
    "space6": (True, 4, 5, 33, 38, 245, 430, 142),
    "space7": (True, 5, 7, 48, 55, 338, 530, 166),
}


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=CASES)
    parser.add_argument("--part", choices=["all", "jet", "odd", "even"], default="all")
    parser.add_argument("--find", type=Path, help="Find and test a new box at the stated scales")
    args = parser.parse_args()
    space, r, l, m, e, prec, digits, rad = CASES[args.case]
    if not space and args.part in ("odd","even"):
        parser.error("The two Cartesian ranks are tested only on spatial examples")
    path = HERE/(args.case+".json")
    if args.find:
        if args.find.exists():
            raise FileExistsError("Choose a new file for the exploratory search")
        path = args.find
        find(space,r,l,m,e,prec,path)
    cfg = json.loads(path.read_text())
    assert [cfg[k] for k in ("inv_delta","inv_eta","inv_eps")] == [10**l,10**m,10**e]
    print(args.case, "radius 1e-"+str(rad), flush=True)
    prove(path,space,r,digits,rad,args.part)


if __name__ == "__main__":
    main()

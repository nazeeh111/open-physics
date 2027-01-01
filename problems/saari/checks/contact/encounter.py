"""Seven positive masses with inertia flat to order 21. Run without -O."""
from decimal import Decimal as D, localcontext
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import argparse
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'jets'))
import check as jets

N = 7
P = 6
R = 5
AZ = [(-1, 0, 1), (-3, 4, 5), (5, -12, 13), (3, 4, 5), (1, 0, 1)]
PAIRS = tuple(combinations(range(N), 2))
assert all(x*x+y*y == h*h for x,y,h in AZ)


def unit(v):
    a = jets.dot(v, v).sqrt()
    return tuple(t/a for t in v)


def initial(t, cfg):
    assert len(t) == 21
    z = t[0]*0
    one = z+1
    eps, delta = one/cfg['inv_mass'], one/cfg['inv_distance']
    m = [one, eps] + [eps*num/cfg['den'] for num in cfg['weights']]
    q = [(z,z,z), (one,z,z)]
    v = [(z,z,z)]
    radii = [one, *t[12:16]]
    for (cx,cy,h),r,zz in zip(AZ,radii,t[16:]):
        d = delta*r*(1-zz*zz).sqrt()
        q.append((one+d*cx/h, d*cy/h, delta*r*zz))
    for k,u in enumerate(q[1:]):
        e = unit(u)
        a = jets.dot(u,u).sqrt()
        b = (z,z,one) if k == 0 else unit((e[0]*e[2],e[1]*e[2],e[2]*e[2]-one))
        speed = (1+t[k])/a.sqrt()
        v.append(tuple(speed*x+t[P+k]*y for x,y in zip(b,e)))
    return m,q,v


def values(t,cfg,last=19):
    m,q,v = initial(t,cfg)
    # All seven acceleration equations, including the primary.
    hist,U = jets.expand(m, q, v, last, pairs=PAIRS)
    pos = [jets.diff(q[i],q[j]) for i,j in PAIRS]
    vel = [jets.diff(v[i],v[j]) for i,j in PAIRS]
    w = [m[i]*m[j] for i,j in PAIRS]
    A = sum(b*jets.dot(x,y) for b,x,y in zip(w,pos,vel))
    K = sum(b*jets.dot(y,y) for b,y in zip(w,vel))/sum(m)
    return [A,K-U[0],*U[1:]],hist


def invert(j):
    # A rounded inverse is enough. The proof checks its actual residual.
    n = len(j)
    rows = [list(row)+[D(i==k) for k in range(n)] for i,row in enumerate(j)]
    for k in range(n):
        a = max(range(k,n), key=lambda i: abs(rows[i][k]))
        rows[a],rows[k] = rows[k],rows[a]
        d = rows[k][k]
        assert d != 0
        rows[k] = [x/d for x in rows[k]]
        for i in range(n):
            if i == k:
                continue
            d = rows[i][k]
            rows[i] = [x-d*y for x,y in zip(rows[i],rows[k])]
    return [row[n:] for row in rows]


def leg(k,x):
    a,b = D(1),x
    for i in range(1,k):
        a,b = b,((2*i+1)*x*b-i*a)/(i+1)
    return b


def start(inv_d, inv_mass):
    # Five consecutive nodes centered at zero, near the middle of P_15.
    zz = []
    for x in map(D,['-.394','-.201','0','.201','.394']):
        for _ in range(10):
            x -= leg(15,x)*(1-x*x)/(15*(leg(14,x)-x*leg(15,x)))
        zz.append(x)
    ww = []
    for x in zz:
        f = leg(14,x)
        for y in zz:
            if x != y:
                f *= x-y
        ww.append(1/f)
    den = 10**32
    cfg = dict(inv_mass=inv_mass,inv_distance=inv_d,den=den,
               weights=[int((a/ww[2]*den).to_integral_value()) for a in ww])
    assert min(cfg['weights'])>0
    return [D(0)]*12+[D(1)]*4+zz,cfg


def find(out, inv_d, inv_mass):
    t,cfg = start(inv_d,inv_mass)
    for step in range(22):
        prec = 162 if step < 6 else (255 if step < 9 else 418)
        with localcontext() as ctx:
            ctx.prec = prec
            f,_ = values(jets.variables(t),cfg)
            C = invert([a.grad for a in f])
            delta = [jets.dot(row,[a.value for a in f]) for row in C]
            print(step,*(f'{x:.5E}' for x in
                [max(map(abs,delta[:12])),max(map(abs,delta[12:])),
                 max(abs(x) for row in C for x in row)]),flush=True)
            t = [x-h for x,h in zip(t,delta)]
            assert max(map(abs,t)) < 5
            cfg['center'] = [str(x) for x in t]
            out.write_text(json.dumps(cfg,indent=2)+'\n')
            if max(map(abs,delta)) < D('1e-222'):
                full,_ = values(t,cfg,last=20)
                print('U20',f'{full[21]:.8E}',flush=True)
                return
    raise RuntimeError('insufficient precision or convergence')


def prove(path):
    # Only the integer endpoints enter the interval calculations. A Decimal
    # matrix gives a convenient preconditioner, never an unchecked inverse.
    cfg = json.loads(path.read_text())
    assert len(cfg['weights']) == 5 and len(cfg['center']) == 21
    assert all(type(k) is int and k > 0 for k in
               [cfg['inv_mass'],cfg['inv_distance'],cfg['den'],*cfg['weights']])
    old = jets.SCALE
    jets.SCALE = S = 10**535
    B = jets.Box
    try:
        center = [B.enclose(Fraction(x)) for x in cfg['center']]
        assert all(x.lo == x.hi for x in center)
        rad = S//10**166
        box = [x.widen(rad) for x in center]
        f,_ = values(center,cfg)
        print('Center evaluated',flush=True)
        jac = [a.grad for a in values(jets.variables(box),cfg)[0]]
        assert len(f) == len(jac) == 21 and all(len(row)==21 for row in jac)
        print('All partial derivatives enclosed',flush=True)
        with localcontext() as ctx:
            ctx.prec = 365
            approx = [[D(x.lo+x.hi)/(2*D(S)) for x in row] for row in jac]
            C = [[B.enclose(Fraction(x)) for x in row] for row in invert(approx)]
        shift = max(jets.dot(row,f).magnitude() for row in C)
        slope = max(sum((jets.dot(row,col)-int(i==j)).magnitude()
                        for j,col in enumerate(zip(*jac))) for i,row in enumerate(C))
        print("Correction/radius and Lipschitz bound",
              f'{D(shift)/rad:.8E}',f'{D(slope)/S:.8E}',flush=True)
        assert shift*32 < rad and slope*32 < S
        assert shift*S + slope*rad < rad*S

        all_f, hist = values(box,cfg,last=20)
        assert len(all_f) == 22
        assert all(x.lo <= 0 <= x.hi for x in all_f[:21])
        m,q,v = initial(box,cfg)
        assert min(x.lo for x in m)>0
        # The primary is at zero and the first satellite is on the first axis.
        vol = q[2][1]*q[3][2]-q[2][2]*q[3][1]
        assert vol.lo > 0 or vol.hi < 0
        dist2 = [jets.dot(jets.diff(q[i],q[j]),jets.diff(q[i],q[j]))
                 for i,j in PAIRS]
        assert all(t.lo > 0 for t in dist2)
        d = jets.diff(q[1],q[2])
        dv = jets.diff(v[1],v[2])
        da2 = jets.diff(hist[2][1],hist[2][2])
        assert (jets.dot(dv,dv)+2*jets.dot(d,da2)).lo > 3*S
        # Direct coefficient of barycentric inertia via the pair formula.
        direct = 0
        for i,j in PAIRS:
            a = [jets.diff(h[i],h[j]) for h in hist]
            direct += m[i]*m[j]*sum(jets.dot(a[k],a[22-k]) for k in range(23))
        direct = direct/sum(m)
        virial = 2*all_f[21]/(21*22)
        assert max(direct.lo,virial.lo) <= min(direct.hi,virial.hi)
        print('Direct and virial enclosures for [t^22] I')
        for a in [direct,virial]:
            assert a.lo*10**126 > 8*S and a.hi*10**126 < 9*S
            print(f'{D(a.lo)/S:.10E}', f'{D(a.hi)/S:.10E}')
        print("PASS seven positive masses, full spatial rank, changing shape,",
              "derivatives 1 through 21 zero, order 22 nonzero")
    finally:
        jets.SCALE = old


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--find',type=Path,
                        help="Run the optional Decimal search and save a trial box here")
    parser.add_argument('--data',type=Path,default=HERE/'seven.json')
    args = parser.parse_args()
    if args.find:
        if args.find.exists():
            raise FileExistsError("Choose a new file for the exploratory search")
        find(args.find,1000,10**95)
        prove(args.find)
    else:
        prove(args.data)


if __name__ == "__main__":
    main()

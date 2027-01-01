"""Five bodies with zero angular momentum and long contact at fixed masses."""
import argparse
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path

from encounter import jets, invert, leg, unit

HERE = Path(__file__).resolve().parent
PAIRS = tuple(combinations(range(5), 2))
DEN = 10**32
EPS_INV = 10**55


def cross(x, y):
    return tuple(x[k-2]*y[k-1]-x[k-1]*y[k-2] for k in range(3))


def initial(t, weights):
    assert len(t) == 16 and len(weights) == 3
    zero, one = t[0]*0, t[0]*0+1
    eps = one/EPS_INV
    m = [one,eps]+[eps*k/DEN for k in weights]
    q = [(zero,zero,zero),(one,zero,zero)]
    v = [(zero,zero,zero)]
    delta, tilt, b = t[13:16]
    for r,y,z in zip([one,t[8],t[9]],[b,-one/20,zero],t[10:13]):
        x = (1-y*y-z*z).sqrt()
        q.append((one+delta*r*x,delta*r*y,delta*r*z))
    for j,x in enumerate(q[1:]):
        e = unit(x)
        if j == 0:
            tangent = (zero,zero,one)
        else:
            a = (zero,tilt,-one)
            d = jets.dot(e,a)
            tangent = unit(tuple(u-d*y for u,y in zip(a,e)))
        speed = (1+t[j])/jets.dot(x,x).sqrt().sqrt()
        v.append(tuple(speed*u+t[4+j]*y for u,y in zip(tangent,e)))
    return m,q,v


def system(t, weights, degree=11):
    m,q,v = initial(t,weights)
    h,U = jets.expand(m,q,v,degree,pairs=PAIRS)
    pos = [jets.diff(q[i],q[j]) for i,j in PAIRS]
    vel = [jets.diff(v[i],v[j]) for i,j in PAIRS]
    w = [m[i]*m[j] for i,j in PAIRS]
    A = sum(b*jets.dot(x,y) for b,x,y in zip(w,pos,vel))
    K = sum(b*jets.dot(y,y) for b,y in zip(w,vel))/sum(m)
    L = [sum(b*cross(x,y)[s] for b,x,y in zip(w,pos,vel)) for s in range(3)]
    return [*L,A,K-U[0],*U[1:]], h


def start():
    with localcontext() as ctx:
        ctx.prec = 82
        zz = []
        for x in map(D,[".324",".613",".836"]):
            for _ in range(8):
                x -= leg(9,x)*(1-x*x)/(9*(leg(8,x)-x*leg(9,x)))
            zz.append(x)
        ww = []
        for x in zz:
            f = leg(8,x)
            for y in zz:
                if x != y:
                    f *= x-y
            ww.append(1/f)
        w = [a/sum(ww) for a in ww]
        bs = [w[1]/(20*w[0]),D("-.05"),D(0)]
        aa = [(1-y*y-z*z).sqrt() for y,z in zip(bs,zz)]
        delta = D("0.001")
        gamma = 1-delta*jets.dot(w,aa)/2
        weights = [int((a*DEN*gamma).to_integral_value()) for a in w]
        assert min(weights)>0
        return [D(0)]*8+[D(1),D(1)]+zz+[delta,D(0),bs[0]], weights


def find(path):
    t,weights = start()
    for step in range(18):
        with localcontext() as ctx:
            ctx.prec = 120 if step < 5 else (192 if step < 8 else 294)
            f,_ = system(jets.variables(t),weights)
            C = invert([a.grad for a in f])
            shift = [jets.dot(row,[a.value for a in f]) for row in C]
            print(step,*(f"{x:.4E}" for x in [max(map(abs,shift[:8])),
                  max(map(abs,shift[8:])),max(abs(x) for r in C for x in r)]),flush=True)
            t = [a-b for a,b in zip(t,shift)]
            assert D("0.0002")<t[13]<D("0.003")
            if max(map(abs,shift)) < D("1e-145"):
                path.write_text(json.dumps(dict(weights=weights,center=list(map(str,t))),
                                           indent=2)+"\n")
                last,_ = system(t,weights,12)
                print("U12", f"{last[-1]:.8E}", "delta",f"{t[13]:.8E}",flush=True)
                return
    raise RuntimeError("Search did not converge")


def check_motion(m,q,v,t,S):
    # Lower bounds for all straight paths, including the primary. Exact
    # coefficient bounds prove the quadratic minimum on every subinterval.
    B = jets.Box
    assert all(x.magnitude()*10**21 < S for x in t[:8])
    assert m[0].lo==m[0].hi==S
    assert all(0<x.lo and x.hi*EPS_INV<=S for x in m[1:])
    for i in range(1,5):
        y = jets.diff(q[i],(B.enclose(1),B.enclose(0),B.enclose(0)))
        assert jets.dot(y,y).hi*500**2 < S
        assert jets.dot(v[i],v[i]).hi < 4*S
    end = B.enclose(Q(1,500))
    assert end.lo==end.hi
    for i,j in PAIRS:
        x = jets.diff(q[i],q[j])
        y = jets.diff(v[i],v[j])
        step = tuple(a*end/128 for a in y)
        for k in range(128):
            left = tuple(a+k*b for a,b in zip(x,step))
            right = tuple(a+b for a,b in zip(left,step))
            for d in [jets.dot(left,left), jets.dot(left,right), jets.dot(right,right)]:
                assert d.lo*8000**2 > S
    # A stricter endpoint comparison than the factor two in the theorem.
    x = jets.diff(q[1],q[2])
    y = jets.diff(v[1],v[2])
    u = tuple(a+end*b for a,b in zip(x,y))
    r0 = jets.dot(x,x).sqrt()
    r1 = jets.dot(u,u).sqrt()
    assert (r1-3*r0).lo*40000 > S
    vol = q[2][1]*q[3][2]-q[2][2]*q[3][1]
    assert vol.lo>0 or vol.hi<0
    # Check the rational inequalities in the continuation argument.
    assert Q(100,99)+1 < 10 and Q(99,100)**2 < Q(499,500)
    T = Q(1,500)
    assert Q(1,500)+2*T+2*T*T < Q(1,100)
    assert Q(1,8000)-2*T*T>Q(1,10000)
    assert Q(100,99)**2+4*Q(10000**2,EPS_INV)<2
    assert 4*Q(10000**2,EPS_INV)+4*Q(100,99)**2/EPS_INV<Q(1,10**45)
    assert (T*Q(1,10**20)+T*T*Q(1,10**45)/2) < (1-2*T*T)*Q(3,10**23)
    assert 4*3*Q(3,10**23)+Q(128,EPS_INV)<Q(1,10**20)
    assert jets.dot(q[1],q[1]).lo==S
    assert 1-64*Q(1,EPS_INV)+Q(499,500)**2*sum(
        Q(x.lo*EPS_INV,S) for x in m[2:])>1
    print("PASS full rank, linear tubes, over threefold edge growth and inertia bounds")


def prove(path):
    cfg = json.loads(path.read_text())
    weights = cfg['weights']
    assert len(weights)==3 and all(type(x) is int and 0<x<DEN for x in weights)
    assert len(set(weights))==3
    assert len(cfg['center'])==16
    old = jets.SCALE
    jets.SCALE = S = 10**385
    B = jets.Box
    try:
        center = [B.enclose(Q(x)) for x in cfg['center']]
        assert all(x.lo==x.hi for x in center)
        rad = S//10**104
        box = [x.widen(rad) for x in center]
        f,_ = system(center,weights)
        jac = [a.grad for a in system(jets.variables(box),weights)[0]]
        assert len(f)==len(jac)==16 and all(len(row)==16 for row in jac)
        with localcontext() as ctx:
            ctx.prec = 260
            C = [[B.enclose(Q(x)) for x in row]
                 for row in invert([[D(x.lo+x.hi)/(2*D(S)) for x in r] for r in jac])]
        shift = max(jets.dot(row,f).magnitude() for row in C)
        slope = max(sum((jets.dot(row,col)-int(i==j)).magnitude()
                        for j,col in enumerate(zip(*jac))) for i,row in enumerate(C))
        print("Correction/radius and Lipschitz bound",
              f'{D(shift)/rad:.8E}',f'{D(slope)/S:.8E}',flush=True)
        assert shift*32<rad and slope*32<S
        assert shift*S+slope*rad<rad*S
        all_f, h = system(box,weights,degree=12)
        assert len(all_f)==17 and all(x.lo<=0<=x.hi for x in all_f[:16])
        m,q,v = initial(box,weights)
        direct = 0
        for i,j in PAIRS:
            a = [jets.diff(k[i],k[j]) for k in h]
            direct += m[i]*m[j]*sum(jets.dot(a[k],a[14-k]) for k in range(15))
        direct = direct/sum(m)
        virial = 2*all_f[-1]/(13*14)
        assert max(direct.lo,virial.lo)<=min(direct.hi,virial.hi)
        for a in [direct,virial]:
            print('[t^14] I',f'{D(a.lo)/S:.10E}',f'{D(a.hi)/S:.10E}')
            assert a.lo*10**71>S and a.hi*10**71<2*S
        check_motion(m,q,v,box,S)
        print("PASS five distinct positive masses, L = 0, derivatives 1 to 13 zero,",
              "order 14 positive")
    finally:
        jets.SCALE = old


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--find',type=Path,help="Optional Decimal search. Use a new path.")
    parser.add_argument('--data',type=Path,default=HERE/'five.json')
    args = parser.parse_args()
    if args.find:
        if args.find.exists():
            raise FileExistsError("Use a new file for the exploratory search")
        find(args.find)
        prove(args.find)
    else:
        prove(args.data)

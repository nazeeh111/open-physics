"""Validated spatial motion of three unequal masses through t = 4.

Uses exact integer interval recurrences and the independent rational jet
test. Run with --write only to regenerate the stored numerical samples.
"""
import argparse
from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "checks" / "jets"))
sys.path.insert(0, str(HERE.parent / "notes" / "continuation"))
from check import Box, SCALE, add, times, diff, dot, expand, require
from check_four import taylor

PAIRS = tuple(combinations(range(3), 2))
H = Box.enclose(Q(1,20))
SPAN = Box(0,H.hi)
N = 26
DATA = HERE/"three.json"


def start():
    mass = [Q(a,13849) for a in (94068,16464,32928)]
    vel = [(0,0,w) for w in (0,2,-1)]
    # The exact calculation uses a second axis of length sqrt(495).
    r,s,g = taylor(mass,vel)
    require([r[e] for e in PAIRS]==[2,6,7],"input triangle")
    require(all(not s[e][n] for e in PAIRS for n in (1,2,3)),"initial flatness")
    require(s[1,2][4]<0,"fourth order sign")
    u=[sum(mass[i]*mass[j]*g[i,j][k] for i,j in PAIRS) for k in range(7)]
    require(not any(u[1:6]) and u[6]>0,"potential jet through six")
    require(sum(m*v[2] for m,v in zip(mass,vel))==0,"initial boost")
    require(sum(m*v[2]**2 for m,v in zip(mass,vel))==u[0],"initial virial")
    print("I first changes at order 8, coefficient", u[6]/28, flush=True)
    J=Box.enclose
    p=[(J(0),J(0),J(0)),(J(2),J(0),J(0)),(J("-2.25"),J(495).sqrt()/4,J(0))]
    return list(map(J,mass)),p,[tuple(map(J,a)) for a in vel],J(u[0])


def series(m,p,v,n):
    return expand(m,p,v,n,pairs=PAIRS)


def side_rate(terms,k):
    # [t^k] (s_23'/2) from a Taylor table of the position differences.
    return sum((j+1)*dot(terms[j+1],terms[k-j]) for j in range(k+1))


def step(m,p,v,u0,idx):
    # Strict inclusion for the position tube, using |a_coordinate| < 4.
    tube=[[x.widen(2*(H*H).hi) for x in row] for row in add(p,times(v,SPAN))]
    acc=times(series(m,tube,v,0)[0][2],2)
    require(all(x.magnitude()<4*SCALE for row in acc for x in row),"tube")
    for i,j in PAIRS:
        y=diff(tube[i],tube[j])
        require(dot(y,y).lo>SCALE,"separation")
    vel=add(v,times(acc,SPAN))
    base,u=series(m,p,v,N-1)
    rem,u_rem=series(m,tube,vel,N)
    rate=side_rate([diff(row[1],row[2]) for row in rem],N)
    side=[diff(row[1],row[2]) for row in base]
    gain=u_rem[N]
    for k in reversed(range(N)):
        if idx or k>=6:
            gain=gain*SPAN+(u[k] if k else u[k]-u0)
        if idx or k>=3:
            rate=rate*SPAN+side_rate(side,k)
    require(gain.lo>0,f"U-U0 sign at step {idx}")
    require(rate.hi<0,f"long side rate at step {idx}")
    y=rem[N+1]
    w=times(rem[N+2],N+2)
    for k in reversed(range(N+1)):
        y=add(base[k],times(y,H))
        w=add(times(base[k+1],k+1),times(w,H))
    return y,w


def display(x,relative=False):
    y=float(x.midpoint())
    p=Q.from_float(y)*SCALE
    err=max(abs(x.lo-p),abs(x.hi-p))
    require(err*(10**8 if relative else 10**12)<=(x.lo if relative else SCALE),
            "precision")
    return y


def centered(m,p):
    c=tuple(dot(m,line)/sum(m) for line in zip(*p))
    return [diff(v,c) for v in p]


def spread(m,p):
    return sum(w*dot(x,x) for w,x in zip(m,p))


def certify():
    m,p,v,u0=start()
    i0=spread(m,centered(m,p))
    rows=[]
    for idx in range(81):
        x,w=centered(m,p),centered(m,v)
        delta=spread(m,x)-i0
        lengths=[dot(diff(p[i],p[j]),diff(p[i],p[j])).sqrt() for i,j in PAIRS]
        row={"q":[list(map(display,z)) for z in x],
             "v":[list(map(display,z)) for z in w],
             "lengths":list(map(display,lengths)),
             "gain":display(delta,True) if idx else 0.}
        if idx%20==0:
            print(f"t={idx/20:g}  r23={row['lengths'][2]:.11f}  change={row['gain']:.12g}",
                  flush=True)
        rows.append(row)
        if idx!=80:
            p,v=step(m,p,v,u0,idx)
    require(49867*SCALE<lengths[2].lo*10000<lengths[2].hi*10000<49868*SCALE,
            "last distance")
    require(15469*SCALE<delta.lo*100000<delta.hi*100000<15470*SCALE,"last gain")
    print("PASS strict shortening of 23 and strict increase of I throughout 0<t<=4.")
    return dict(mass=list(map(display,m)),inertia=display(i0),dt=.05,frames=rows)


if __name__=="__main__":
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument("--write",action="store_true")
    result=args.parse_args()
    data=certify()
    if result.write:
        DATA.write_text(json.dumps(data,separators=(",",":"))+"\n")
    require(json.loads(DATA.read_text())==data,"published data disagree")
    print("PASS 81 samples of centered positions, velocities, lengths and inertia.")

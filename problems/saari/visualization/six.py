"""An affine force test at a noncentral configuration of six bodies.

Pure integer interval arithmetic with a 90-decimal-place mesh. Use --write
only to reproduce the certified trajectory file. All motion is Newtonian.
"""

import argparse
from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "checks" / "jets"))
from check import Box, SCALE, add, times, diff, dot, expand, require

B = [(-1, 3, 0), (1, 1, 0), (3, 1, 0), (-2, 0, 0), (0, 0, 2), (0, 0, -2)]
REL = [(1, -7, 4, 2, 0, 0), (1, -5, 2, 0, 1, 1)]
LABELS = range(6)
AXES = range(3)
PAIRS = tuple(combinations(LABELS, 2))
J = Box.enclose
DATA = HERE / "six.json"


def choose_pivot(matrix, k):
    i = max(range(k, len(matrix)), key=lambda i: matrix[i][k].magnitude())
    matrix[i], matrix[k] = matrix[k], matrix[i]
    if matrix[k][k].lo <= 0 <= matrix[k][k].hi:
        return False
    d = matrix[k][k]
    matrix[k] = [a/d for a in matrix[k]]
    for i in range(len(matrix)):
        if i != k:
            c = matrix[i][k]
            matrix[i] = [a-c*b for a, b in zip(matrix[i], matrix[k])]
    return True


def parameters():
    for r in REL:
        require(sum(r) == 0 and all(dot(r, row) == 0 for row in zip(*B)), "relation")
    require(REL[0][3] and REL[1][4] and not REL[0][4], "independence")
    # The first three planar vertices and the positive pole are an affine frame.
    x, y, z = [diff(B[i], B[0]) for i in (1, 2, 4)]
    require((x[0]*y[1]-x[1]*y[0])*z[2] != 0, "frame")
    g = {}
    for i, j in PAIRS:
        u = diff(B[i], B[j])
        s = dot(u, u)
        g[i, j] = g[j, i] = 1/(J(s).sqrt()*s)
    # Unit mass at each pole, then solve for the four equatorial masses.
    # The z component of each tested force vanishes by reflection.
    rows = []
    for r in REL:
        for k in (0, 1):
            a = [sum(r[i]*(B[i][k]-B[j][k])*g[i, j]
                     for i in LABELS if i != j) for j in LABELS]
            rows.append(a[:4] + [-a[4]-a[5]])
    for k in range(4):
        require(choose_pivot(rows, k), "mass matrix")
    m = [row[-1] for row in rows] + [J(1), J(1)]
    m = [w/sum(m) for w in m]
    require(all(w.lo*10>SCALE for w in m), "positive masses")
    # The trace condition and six scalar rows acting on the six entries
    # of the metric. Use coefficients of x^2,y^2,z^2,xy,xz,yz.
    coeffs = []
    for i, j in PAIRS:
        x, y, z = diff(B[i], B[j])
        coeffs.append([x*x, y*y, z*z, x*y, x*z, y*z])
    rows = [[sum(m[i]*m[j]*a for (i,j),a in zip(PAIRS,c)) for c in zip(*coeffs)]]
    for r in REL:
        for k in AXES:
            values = []
            for i, j in PAIRS:
                u = diff(B[i], B[j])
                values.append((r[i]*m[j]-r[j]*m[i])*u[k]*g[i,j]/dot(u,u))
            rows.append([dot(values, c) for c in zip(*coeffs)])
    for k in LABELS:
        require(choose_pivot(rows, k), "rank of metric test")
    print("PASS four mass pivots and six metric pivots.", flush=True)
    return m


def center(m, p):
    shift = tuple(dot(m, line)/sum(m) for line in zip(*p))
    return [diff(u, shift) for u in p]


def square(m, p):
    return sum(w*dot(u, u) for w, u in zip(m, p))


def cross(x, y):
    return (x[1]*y[2]-x[2]*y[1], x[2]*y[0]-x[0]*y[2], x[0]*y[1]-x[1]*y[0])


def start():
    m = parameters()
    p = center(m, [tuple(map(J, a)) for a in B])
    rows, u = expand(m, p, [(J(0),)*3]*6, 0, pairs=PAIRS)
    acc = times(rows[2], 2)
    # The affine acceleration map is a block matrix by reflection.
    # Columns of its negative linear part recovered from true differences.
    dx = [x/2 for x in diff(acc[1],acc[2])]
    dy = [x+y/2 for x,y in zip(dx,diff(acc[1],acc[0]))]
    dz = [x/4 for x in diff(acc[5],acc[4])]
    off = dy[0]+dx[1]
    require(min(dx[0].lo, dz[2].lo, (4*dx[0]*dy[1]-off*off).lo)>0,
            "positive definite symmetric part")
    print("PASS symmetric part of the negative acceleration map.", flush=True)
    i0 = square(m, p)
    u0 = u[0]
    d = square(m, acc)
    require((d*i0-u0*u0).lo > 0, "noncentral")
    moments, gaps = [], []
    for k in AXES:
        s = i0 - sum(w*x[k]*x[k] for w,x in zip(m,p))
        w = u0 + sum(b*x[k]*a[k] for b,x,a in zip(m,p,acc))
        moments.append(s)
        gaps.append(d*s-u0*w)
    # Axis (1,0,h). All mixed xz entries vanish by reflection.
    h = (-gaps[0]/gaps[2]).sqrt()
    omega = (u0/(moments[0]+h*h*moments[2])).sqrt()
    axis = (omega, J(0), h*omega)
    v = [cross(axis, x) for x in p]
    rows, u = expand(m, p, v, 6, pairs=PAIRS)
    require((square(m,v)-u0).magnitude()*10**58<SCALE, "virial")
    require(all(a.magnitude()*10**58<SCALE for a in u[1:4]), "jet enclosure")
    print("m", [float(x.midpoint()) for x in m], "I", float(i0.midpoint()), "U", float(u0.midpoint()))
    print("omega", [float(x.midpoint()) for x in axis])
    require(u[4].lo*10**9>8283*SCALE and u[4].hi*10**9<8284*SCALE, "sixth order")
    print("coefficients of U", [float(x.midpoint()) for x in u], flush=True)
    for j, r in enumerate(REL):
        for k in range(5):
            entry = [dot(r, row) for row in zip(*rows[k])]
            if k < 4:
                require(all(x.magnitude()*10**58 < SCALE for x in entry), "relation jet")
            else:
                if j == 0:
                    require(entry[0].hi*10**6 < -735*SCALE and
                            entry[0].lo*10**6 > -736*SCALE, "fourth order")
                print(j, [float(x.midpoint()) for x in entry], flush=True)
    return m, p, v, i0, u0

# Normalized time step, the whole step interval, degree and step count.
DT = Q(1,10)
H = J(DT)
SPAN = Box(0, H.hi)
N = 20
STEPS = 65


def residual(x):
    return tuple(dot(REL[0], column)/2 for column in zip(*x))


def step(m, p, v, u0, n):
    # Verify the entire step lies inside the position tube by first exit.
    tube = [[a.widen(2*(H*H).hi) for a in row] for row in add(p, times(v, SPAN))]
    for i, j in PAIRS:
        u = diff(tube[i],tube[j])
        require(dot(u,u).lo*10>9*SCALE, f"pair separation at {n}")
    a = times(expand(m, tube, v, 0, pairs=PAIRS)[0][2], 2)
    require(all(x.magnitude()<4*SCALE for u in a for x in u), "acceleration tube")
    box_v = add(v, times(a, SPAN))
    base, u = expand(m, p, v, N-1, pairs=PAIRS)
    rem, urem = expand(m, tube, box_v, N, pairs=PAIRS)
    # At the first point use the exact zero coefficients from the proof.
    # Test the first possibly nonzero power after division by h^4 or h^3.
    inc = urem[N]
    motion = (N+1)*residual(rem[N+1])[0]
    for k in reversed(range(N)):
        if n or k >= 4:
            inc = inc*SPAN + (u[k] if k else u[0]-u0)
        if n or k >= 3:
            motion = motion*SPAN + (k+1)*residual(base[k+1])[0]
    require(inc.lo>0 and motion.hi<0, f"strict motion at {n}")
    x, w = rem[N+1], times(rem[N+2], N+2)
    for k in reversed(range(N+1)):
        x = add(base[k], times(x, H))
        w = add(times(base[k+1], k+1), times(w, H))
    return x, w


def display(x):
    y = float(x.midpoint())
    p = Q.from_float(y)*SCALE
    require(max(abs(x.lo-p), abs(x.hi-p))*10**11 < SCALE, "sample accuracy")
    return y


def certify():
    m, p, v, i0, u0 = start()
    frames = []
    for j in range(STEPS+1):
        x, w = center(m,p), center(m,v)
        gain = (square(m,x)-i0)/i0
        delta = residual(x)
        error = dot(delta, delta).sqrt() if j else J(0)
        predict = diff(x[3],delta)
        if j and j % 5 == 0:
            print(f"t={float(j*DT):.2f}  affine error={display(error):.12g}  "
                  f"relative change={display(gain):.12g}", flush=True)
        frames.append(dict(q=[list(map(display,row)) for row in x],
                           v=[list(map(display,row)) for row in w],
                           predict=list(map(display,predict)),
                           error=display(error), gain=display(gain) if j else 0.))
        if j<STEPS:
            p, v = step(m, p, v, u0, j)
    require(error.lo*100000>99921*SCALE and error.hi*100000<99922*SCALE, "last error")
    require(gain.lo*10**6>9018*SCALE and gain.hi*10**6<9019*SCALE, "last change")
    print("PASS separation, increasing inertia, decreasing x residual for 0<t<=6.5.")
    return dict(mass=list(map(display,m)), inertia=display(i0), dt=float(DT), frames=frames)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = certify()
    if args.write:
        DATA.write_text(json.dumps(data, separators=(",",":"))+"\n")
    require(json.loads(DATA.read_text()) == data, "published samples disagree")
    print("PASS 66 frames of positions, velocities, predicted fourth point and measurements.")

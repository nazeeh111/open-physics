"""Finite-box comparison on a six-edge binary ring.

All pin configurations are tested. Results are finite matrix diagnostics.
"""
from itertools import product
import numpy as np
import scipy.linalg as la

n = 6
dim = 1 << n
idx = np.arange(dim)
eye = np.eye(dim)
x = [eye[idx^(1<<e)] for e in range(n)]
z = [np.diag(1-2*((idx>>e)&1)) for e in range(n)]


def adj(a):
    return a.conj().T


def check(j, strength):
    # Binary frame changes at vertices. A diagonal basis change supplies local phases.
    phase = la.expm(.12j*sum(z[e]@z[e-1] for e in range(n)))
    vertices = [-j*phase@x[e-1]@x[e]@adj(phase) for e in range(n)]
    field = strength*sum(.72*z[e]+.46*x[e] for e in range(n))
    k = sum(vertices)+field
    if strength:
        assert la.norm(field@vertices[0] - vertices[0]@field) > 1e-4
    t = la.expm(-k/2)
    tinv = la.expm(k/2)
    r = [t @ ((eye-z[e])/2) @ tinv for e in range(n)]
    assert max(la.norm(a@b-b@a) for a,b in product(r,repeat=2)) < 1e-9
    h = [[adj(a)@a, adj(eye-a)@(eye-a)] for a in r]
    box_size = 3
    boxes = [tuple((i+b)%n for b in range(box_size)) for i in range(n)]
    cut_cost = []
    for i in range(n):
        cost = 0.
        for k in range(n):
            weight = sum(i in box and k in box for box in boxes)/box_size
            cost += (1-weight)*la.norm(r[i]@adj(r[k])-adj(r[k])@r[i],2)
        cut_cost.append(cost)

    def gap(box,bits):
        a = sum(h[e][b] for e,b in zip(box,bits))
        kernel = 1<<(n-len(box))
        vals = la.eigvalsh(a)
        assert max(abs(vals[:kernel])) < 1e-8 and vals[kernel] > 1e-7
        return vals[kernel]

    local = min(gap(box,bits) for box in boxes for bits in product((0,1),repeat=box_size))
    global_gap = min(gap(range(n),bits) for bits in product((0,1),repeat=n))
    lower = local-max(cut_cost)
    assert global_gap >= lower-1e-9
    print(f"J={j:.3f}, field={strength:.3f}, local={local:.6f}, penalty={max(cut_cost):.6f},"
          f" comparison={lower:.6f}, full={global_gap:.6f}")
    return lower,global_gap


assert check(.08,0.)[0] > .1
assert check(.08,.03)[0] > .1
assert check(.8,.03)[0] < 0

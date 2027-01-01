"""Optional variational search. The frozen trial is checked independently."""
import argparse
import json
from pathlib import Path

import numpy as np
from quantum_ruler.trial import Emitter, observables, check_trial


def interactions(ratio):
    z = np.diag([.5, -.5])
    p = np.array([[0., 1.], [0., 0.]])
    def dot(op):
        return (np.kron(op(z), op(z)) +
                (np.kron(op(p), op(p.T))+np.kron(op(p.T), op(p)))/2)
    rung = dot(lambda x:x)
    leg = dot(lambda x:np.kron(x, np.eye(2)))+dot(lambda x:np.kron(np.eye(2), x))
    return leg+ratio*(np.kron(rung, np.eye(4))+np.kron(np.eye(4), rung))/2


def update(a, b, outer, inner, gate, limit):
    x = np.einsum('i,iaj,j,jbk,k->iabk', outer, a, inner, b, outer, optimize=True)
    y = gate @ x.transpose(1, 2, 0, 3).reshape(16, -1)
    side = len(outer)
    m = y.reshape(4, 4, side, side).transpose(2, 0, 1, 3).reshape(side*4, -1)
    u, s, v = np.linalg.svd(m, full_matrices=False)
    d = min(limit, np.count_nonzero(s > 1e-11))
    left = u[:, :d].reshape(side, 4, d)/outer[:, None, None]
    right = v[:d, :].reshape(d, 4, side)/outer[None, None, :]
    return left, right, s[:d]/np.linalg.norm(s[:d])


def train(ratio, limit):
    e, v = np.linalg.eigh(interactions(ratio))
    a = b = np.array([[[0.], [1.], [-1.], [0.]]])/np.sqrt(2)
    l = m = np.ones(1)
    for dt, num in [(.25,80), (.08,80), (.025,80), (.008,80),
                    (.002,90), (.0005,90), (.0001,120)]:
        gate = (v*np.exp(-dt*e))@v.T
        for _ in range(num):
            a, b, m = update(a, b, l, m, gate, limit)
            b, a, l = update(b, a, m, l, gate, limit)
    return a, b, l, m


def quantize(x, scale):
    return np.rint(x*scale).astype(np.int64).tolist()


def canonical(x, scale):
    d = x.shape[0]
    u, _, vt = np.linalg.svd(x.reshape(d, -1), full_matrices=False)
    v = (u@vt).reshape(d, 4, d).transpose(1, 0, 2)
    return quantize(v*(1-1e-10), scale)


def channel(em):
    d = em.d
    return (sum(np.kron(t, t) for t in em.a.astype(float))*d +
            np.outer(em.slack.astype(float).ravel(), np.eye(d).ravel()))/float(em.denom)


def freeze(a, b, l, m):
    scale, pot = 2**46, 2**37
    matrices = [canonical(x, scale) for x in (a*m, b*l)]
    a, b = (Emitter(t, scale) for t in matrices)
    values, den = observables(a, b)
    d = a.d
    fix = np.eye(d).ravel()
    lhs = np.eye(d*d)-channel(a)@channel(b)+np.outer(fix, fix)/d
    ys = []
    for val in values:
        y = np.linalg.solve(lhs, np.array(val, float).ravel()/float(den)).reshape(d, d)
        ys.append(quantize((y+y.T)/2, pot))
    return dict(scale=scale, emitters=matrices, potential_scale=pot, potentials=ys)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--bond", type=int, default=32)
    parser.add_argument("--ratio", type=float, choices=(0.55,0.593,3.58), required=True)
    args = parser.parse_args()
    data = freeze(*train(args.ratio, args.bond))
    with args.output.open('x') as out:
        json.dump(data, out, separators=(',', ':'))
        out.write('\n')
    print([float(t) for t in check_trial(args.output)])

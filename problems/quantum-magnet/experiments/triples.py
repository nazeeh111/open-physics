"""Four-spin triple penalties, Bell readout and the noncommuting family.

Uses a matrix representation of the frequency-resolved physical generator.
All tests can be repeated with ./run experiments/triples.py.
Only --record replaces the result in runs/.
"""
from __future__ import annotations
import argparse
import hashlib
import itertools
import json
from functools import reduce
from pathlib import Path

import numpy as np
from scipy.linalg import expm
from scipy.special import expit

ROOT = Path(__file__).resolve().parents[1]
I = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.diag([1., -1.]).astype(complex)
PAULIS = (X, Y, Z)
ONE = np.eye(16, dtype=complex)
TOL = 3e-10


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def kron(*a):
    return reduce(np.kron, a)


def site(i, a):
    return kron(*(a if x == i else I for x in range(4)))


def adj(a):
    return a.conj().T


def prob(x):
    return float(x.real)


def size(a):
    return float(np.linalg.norm(a, ord=2))


def columns(a):
    d, v = np.linalg.eigh(a)
    return v[:, d > .5]


def bell(v):
    t = v.reshape(-1)
    return np.outer(t, t.conj())/2


SINGLE = [site(i, a) for a in PAULIS for i in range(4)]
W = (ONE + sum(kron(a, a, a, a) for a in PAULIS))/4


def terms(coeffs, parity):
    """Begin with the three cyclic (or anticyclic) words on sites 2,3,4."""
    coeffs = np.array(coeffs, dtype=float)
    coeffs /= np.linalg.norm(coeffs)
    words = [[PAULIS[(j+parity*i) % 3] for i in range(3)] for j in range(3)]
    left = [kron(I, *w) for w in words]
    checks = [sum(c*t for c, t in zip(coeffs, left))]
    for i in range(3):
        checks.append(sum(c*(kron(*(w[i],)*4) @ t)
                          for c, t, w in zip(coeffs, left, words)))
    return checks


def setup(coeffs, parity):
    checks = terms(coeffs, parity)
    h = sum((ONE-s)/6 for s in checks)
    op = W @ checks[0] @ W
    p, m = (W+op)/2, (W-op)/2
    v = columns(p)
    levels = [p, ONE-W, m]
    assert v.shape == (16, 2)
    tests = [size(op.conj()+op), size(p.conj()-m),
             size(h-(2/3)*(ONE-op)), size(op @ op-W)]
    for i, s in enumerate(checks):
        tests += [size(s@s-ONE), size(s-adj(s)), size(s@p-p)]
        for a in PAULIS:
            g = site(i, a)
            tests.append(size(s@g-g@s))
    first = max(size(a@b-b@a) for a,b in itertools.combinations(checks, 2))
    tests.extend(size(p@a@p) for a in SINGLE)
    for a in SINGLE:
        for b in SINGLE:
            tests.append(abs(np.trace(p@a@b)/2-np.trace(a@b)/16))
    # The twelve ideal exit states and their logical qubit effects.
    entries = []
    for a in PAULIS:
        for signs in itertools.product([1., -1.], repeat=3):
            if np.prod(signs) < 0:
                continue
            first_spin = site(0,a)
            proj = W.copy()
            for i, sign in enumerate(signs):
                proj = proj @ ((ONE+sign*first_spin@site(i+1,a))/2)
            q = first_spin @ proj @ first_spin
            effect = 2*adj(v)@proj@v
            tests.extend([size(q@q-q), abs(np.trace(q)-1),
                          size(effect@effect-effect), abs(np.trace(effect)-1)])
            entries.append((q, effect))
    tests += [size(sum(q for q,_ in entries)-(ONE-W))]
    for a in (I,X,Y,Z):
        tests.append(size(sum(b*np.trace(b@a) for _,b in entries)
                          -2*(a+I*np.trace(a))))
    swap = np.eye(4).reshape(2,2,2,2).transpose(1,0,2,3).reshape(4,4)
    bar = kron(v.conj(),I)
    test = bell(v) + bar@((np.eye(4)+swap)/6)@adj(bar)
    test += sum(kron(q,b.T)/2 for q,b in entries)
    tests += [size(np.trace(test.reshape(16,2,16,2),axis1=1,axis2=3)-ONE/2),
              max(0., -float(np.linalg.eigvalsh(test)[0]))]
    return h, levels, v, entries, test, first, float(max(tests))


def liouvillian(h, levels, beta):
    # Row-major vectorization. Frequencies are multiples of 2/3.
    g = -1j*(kron(h,ONE)-kron(ONE,h.T))
    out = np.zeros_like(ONE)
    for a in SINGLE:
        for gap in range(-2,3):
            jump = sum(b@a@c for j,b in enumerate(levels)
                       for k,c in enumerate(levels) if j-k == gap)
            weight = expit(-2*beta*gap/3)
            g += weight*kron(jump, jump.conj())
            out += weight*adj(jump)@jump
    return g - (kron(out,ONE)+kron(ONE,out.T))/2


def analytic(beta):
    u = expit(-2*beta/3)
    v = 1-u
    return np.array([[-12*u,4*v,0],[2*u,-6,2*v],[0,4*u,-12*v]])


def traceless(v, entries, a):
    images = [v@a@adj(v),sum(q*np.trace(b@a) for q,b in entries),v.conj()@a.T@v.T]
    return np.stack([x.reshape(-1) for x in images], axis=1)


def compare(coeffs, parity):
    h, levels, v, entries, test, comm, algebra = setup(coeffs,parity)
    generators = []
    results = []
    initial = bell(v).reshape(16,2,16,2).transpose(0,2,1,3).reshape(256,4)
    block = [levels[0],levels[2]]+[q for q,_ in entries]
    bases = [kron(columns(r),I) for r in block]
    for beta in [0., 2.5, 8., 16.]:
        g = liouvillian(h,levels,beta)
        tiny = analytic(beta)
        for a in PAULIS:
            z = traceless(v,entries,a)
            generators.append(size(g@z-z@tiny))
        for t in [.04, 1., 40.]:
            w = expm(g*t) @ initial
            rho = w.reshape(16,16,2,2).transpose(0,2,1,3).reshape(32,32)
            aa,bb,dd = expm(tiny*t)[:,0]
            predicted = (1+3*aa+6*bb+dd)/4
            bound = 0.
            pinched = np.zeros_like(rho)
            for b in bases:
                reduced = adj(b)@rho@b
                pinched += b@reduced@adj(b)
                bound += b.shape[1]*np.linalg.eigvalsh(reduced)[-1]/4
            value = prob(np.trace(rho@test))
            require(abs(bound-value) < TOL and abs(predicted-value) < TOL,
                    'Bell test, block dual bound or three-state prediction')
            generators += [size(pinched-rho), abs(np.trace(rho)-1),
                           size(np.trace(rho.reshape(16,2,16,2),axis1=0,axis2=2)-I/2)]
            results.append([float(beta),t,float(predicted),value,float(bound)])
    require(max(generators) < TOL and algebra < TOL,"operator reduction")
    return dict(coefficients=coeffs, parity=parity, commutator=comm,
                max_algebra_error=algebra,max_dynamics_error=float(max(generators)),
                values=results)


def agrees(a,b):
    if type(a) != type(b):
        return False
    if isinstance(a,dict):
        return a.keys()==b.keys() and all(agrees(a[k],b[k]) for k in a)
    if isinstance(a,list):
        return len(a)==len(b) and all(agrees(x,y) for x,y in zip(a,b))
    return abs(a-b) < TOL*(1+abs(b)) if isinstance(b,float) else a==b


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record",action="store_true")
    options = parser.parse_args()
    here = Path(__file__).resolve()
    output = ROOT/"runs"/"triples.json"
    cases = []
    for coeffs in [[1,0,0],[3,4,0],[1,1,1],[2,-3,7]]:
        for parity in [-1,1]:
            r = compare(coeffs,parity)
            print(coeffs,parity, r["commutator"], r["max_dynamics_error"],flush=True)
            cases.append(r)
    require(cases[0]['commutator']<1e-13 and cases[-1]['commutator']>1,"contrast")
    data = dict(sources={here.name: hashlib.sha256(here.read_bytes()).hexdigest()},
                columns=["beta J","time","analytic","decoder","block upper"],
                tolerance=TOL,cases=cases)
    if options.record:
        temp = ROOT/"work"/"triples-new.json"
        temp.parent.mkdir(exist_ok=True,parents=True)
        temp.write_text(json.dumps(data,indent=2,allow_nan=False)+"\n")
        temp.replace(output)
    else:
        require(agrees(data,json.loads(output.read_text())),"record mismatch")
    print("Triples checked. Largest Bell discrepancy",
          max(abs(b-c) for r in cases for _,_,a,b,c in r['values']))

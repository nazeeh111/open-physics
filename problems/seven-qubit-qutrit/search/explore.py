"""Resumable full complex search, including pure and impure targets.

Numerical diagnostics only. A small floating-point residual is never
accepted as a code. Each stage is cross-checked by dense tensor products
and reduced density matrices before it becomes a checkpoint.
"""
from argparse import ArgumentParser
import ctypes as ct
from hashlib import sha256
from itertools import combinations, product
import json
from math import comb
from pathlib import Path
import os
import subprocess
import sys
import tempfile

import numpy as np
import scipy
from scipy.optimize import minimize


BASE = Path(__file__).resolve().parent
PAULI = np.array([[[1, 0], [0, 1]], [[0, 1], [1, 0]],
                  [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
FLAGS = ['-O3', '-std=c++17', '-fPIC', '-shared']


def labels():
    for wt in [1, 2]:
        for places in combinations(range(7), wt):
            for xyz in product((1, 2, 3), repeat=wt):
                e = [0]*7
                for i, axis in zip(places, xyz):
                    e[i] = axis
                yield tuple(e)


ERRORS = tuple(labels())


def masks(axes):
    return np.array([sum(1 << j for j, a in enumerate(e) if a in axes)
                     for e in ERRORS], dtype=np.int32)


FLIP = masks((1, 2))
SIGN = masks((2, 3))
PHASE = np.array([1j**e.count(2) for e in ERRORS], dtype=np.complex128)


def require(b, what):
    if not b:
        raise ValueError(what)


def build(out):
    source = BASE/'score.cpp'
    name = 'score-' + sha256(source.read_bytes()).hexdigest()[:16] + '.so'
    # The output directory belongs exclusively to the invoking user.
    path = out/name
    if not path.exists():
        with tempfile.TemporaryDirectory(dir=out) as tmp:
            binary = Path(tmp)/name
            subprocess.run([os.environ.get('CXX', 'c++'), *FLAGS,
                            str(source), '-o', str(binary)], check=True)
            binary.replace(path)
    lib = ct.CDLL(str(path))
    lib.score.restype = lib.penalty.restype = ct.c_double
    lib.score.argtypes = [ct.c_int]*2 + [ct.c_void_p]*9
    lib.penalty.argtypes = [ct.c_int] + [ct.c_void_p]*7
    return lib


def ptrs(*arrays):
    for a in arrays:
        require(a.flags.c_contiguous, 'non-contiguous input')
        yield a.ctypes.data


def square_sum(v):
    return float(np.vdot(v, v).real)


class Objective:
    def __init__(self, lib, weight, target, scale, linear):
        self.lib = lib
        self.weight = np.ascontiguousarray(weight, dtype=float)
        self.d = np.empty(210)
        self.r = np.empty(210)
        self.A = np.empty(8)
        self.terms = tuple(np.ascontiguousarray(v, dtype=float) for v in (target, scale, linear))
        require(self.weight.shape == (210,) and all(v.shape == (8,) for v in self.terms),
                'length of weights')
        self.active = any(np.any(v) for v in self.terms[1:])

    def evaluate(self, y, report=False):
        require(y.dtype == np.float64 and y.size in (512, 768), 'expected 2 or 3 complex columns')
        x = y.view(complex).reshape(128, -1)
        k = x.shape[1]
        u = np.ascontiguousarray(np.linalg.inv(x.conj().T @ x))
        g = np.empty_like(x)
        value = self.lib.score(k, 210, *ptrs(FLIP, SIGN, PHASE, self.weight,
                                            x, u, g, self.d, self.r))
        if self.active or report:
            value += self.lib.penalty(k, *ptrs(x, u, *self.terms, g, self.A))
        require(np.isfinite(value) and np.isfinite(g).all(), 'nonfinite score')
        return value, g.ravel().view(float)


def direct(V):
    # Build each matrix from its 2 by 2 factors. Bit zero is printed first.
    k = V.shape[1]
    residuals, means = [], []
    for word in ERRORS:
        e = np.ones((1, 1))
        for a in word:
            e = np.kron(PAULI[a], e)
        B = V.conj().T @ (e @ V)
        means.append(np.trace(B).real / k)
        residuals.append(square_sum(B - np.eye(k)*means[-1]))
    # Recover all A_j from 2^|T| tr(rho_T^2) = sum_{supp E <= T} r_E^2.
    A = []
    for j in range(8):
        q = 0.
        for T in combinations(range(7), j):
            axes = T + tuple(i for i in range(7) if i not in T) + (7,)
            M = V.reshape([2]*7+[k]).transpose(axes).reshape(2**j, -1)
            q += 2**j * square_sum(M @ M.conj().T / k)
        A.append(q - sum(A[i]*comb(7-i, j-i) for i in range(j)))
    return tuple(map(np.array, (residuals, means, A)))


def pack(X):
    return np.ascontiguousarray(X, dtype=complex).ravel().view(float)


def verify(V, obj, expected=None):
    require(np.linalg.norm(V.conj().T @ V - np.eye(V.shape[1])) < 1e-10, 'isometry')
    val, g = obj.evaluate(pack(V), report=True)
    d, r, A = direct(V)
    for v, ref in zip([obj.d, obj.r, obj.A], [d, r, A]):
        np.testing.assert_allclose(v, ref, atol=2e-10, rtol=1e-11)
    if expected is not None:
        np.testing.assert_allclose(d.sum(), expected, atol=1e-12, rtol=1e-12)
    return val, d, r, A, np.linalg.norm(g)


def table(name):
    return np.loadtxt(BASE.parent/'checks'/(name+'.txt'), dtype=complex) / np.sqrt(128.)


def control(lib):
    rng = np.random.default_rng(803321)
    z = np.zeros(8)
    f = Objective(lib, np.ones(210), z, z, z)
    words = {0}
    for row in (15, 51, 85):
        words |= {x ^ row for x in words}
    steane = np.zeros((128, 2), complex)
    steane[list(words), 0] = 1/np.sqrt(8.)
    steane[[127 ^ x for x in words], 1] = 1j/np.sqrt(8.)
    require(verify(steane, f, 0.)[-1] < 1e-10, 'Steane gradient')
    for name, val in [('one', 8./3), ('two', 2.)]:
        verify(table(name), f, val)
    f = Objective(lib, np.linspace(.9, 5., 210), np.arange(8)*.6,
                  np.linspace(.05, .2, 8), np.linspace(-.1, .1, 8))
    for k in (2, 3):
        y = rng.standard_normal(256*k)
        V = np.linalg.qr(y.view(complex).reshape(128, k))[0]
        val, d, r, A, _ = verify(V, f)
        v, grad = f.evaluate(y)
        t, s, b = f.terms
        np.testing.assert_allclose(v, d @ f.weight + (A-t)**2 @ s + A @ b, atol=1e-9, rtol=1e-12)
        np.testing.assert_allclose(v, val, atol=1e-9, rtol=1e-12)
        for _ in range(6):
            u = rng.standard_normal(256*k)
            eps = 2.e-5
            fd = (f.evaluate(y+eps*u)[0] - f.evaluate(y-eps*u)[0]) / (2*eps)
            np.testing.assert_allclose(fd, u @ grad, atol=5e-7, rtol=5e-7)
    print('PASS: Steane, both sign tables, direct tensor products, marginals, 12 derivatives.', flush=True)


# Exploratory targets (A1,A2,A3) inside the necessary linear bounds.
# No target, penalty or starting family is assumed exhaustive.
TARGETS = [(0., 0., .07), (0., 0., .20), (0., 0., 1/3),
           (.01, .12, .19), (.025, .45, .10), (.095, .12, .075)]
STAGES = [(8., 25.), (1., 8.), (1., 1.), (1., 0.)]
STARTS = ['one', 'two', 'complex', 'complex2']


def initial(trial):
    rng = np.random.default_rng(4765000 + trial)
    k = trial % len(STARTS)
    x = rng.standard_normal((128, 3)) + 1j*rng.standard_normal((128, 3))
    if k < 2:
        x = table(STARTS[k]) + .008*x
    return np.linalg.qr(x)[0]


def objective(lib, trial, stage):
    t = np.zeros(8)
    t[1:4] = TARGETS[trial // len(STARTS)]
    one, strength = STAGES[stage]
    scale = np.zeros(8)
    linear = np.zeros(8)
    scale[1:4] = strength*np.array([25., 1., 9.])
    if t[1] == t[2] == 0:
        linear[1:3] = strength
    return Objective(lib, np.r_[np.full(21, one), np.ones(189)], t, scale, linear)


def digest():
    files = [Path(__file__), BASE/'score.cpp', BASE.parent/'checks'/'one.txt',
             BASE.parent/'checks'/'two.txt']
    return sha256(b'\0'.join(p.read_bytes() for p in files)).hexdigest()


def run(out, lib, trial, iterations):
    require(0 <= trial < len(TARGETS)*len(STARTS), 'unknown trial')
    V = initial(trial)
    config = json.dumps([digest(), iterations, trial, np.__version__, scipy.__version__])
    previous = sha256(pack(V).tobytes()).hexdigest()
    for j, _ in enumerate(STAGES):
        path = out/f'trial-{trial:02d}-{j}.npz'
        f = objective(lib, trial, j)
        cached = path.exists()
        if cached:
            with np.load(path, allow_pickle=False) as c:
                require(str(c['config']) == config and str(c['previous']) == previous,
                        f'{path} does not belong to this run. Use a fresh output directory.')
                V = c['V']
                nit, info = int(c['steps']), str(c['message'])
                val, d, r, A, g = verify(V, f)
                for ref, key in [(val, 'value'), (d, 'd'), (r, 'r'), (A, 'A'), (g, 'gradient')]:
                    np.testing.assert_allclose(c[key], ref, rtol=1.e-8, atol=1.e-10)
        else:
            res = minimize(f.evaluate, pack(V), jac=True, method='L-BFGS-B',
                           options=dict(maxcor=18, ftol=5.e-14, gtol=1.e-10, maxiter=iterations))
            nit, info = res.nit, str(res.message)
            V = np.linalg.qr(res.x.view(complex).reshape(128, 3))[0]
            val, d, r, A, g = verify(V, f)
            with tempfile.NamedTemporaryFile(dir=out, delete=False) as fp:
                np.savez(fp, V=V, config=config, previous=previous, value=val, d=d, r=r,
                         A=A, gradient=g, steps=nit, message=info)
            Path(fp.name).replace(path)
        previous = sha256(path.read_bytes()).hexdigest()
        print(json.dumps(dict(trial=trial, stage=j, cached=cached, steps=nit, message=info,
                              F=d.sum(), A=A[1:4].tolist(), maximum=d.max(),
                              objective=val, gradient=g)), flush=True)
        if d.sum() < 1.e-10:
            raise SystemExit('Small residual requires separate exact analysis: '+str(path))


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('--out', type=Path, required=True, help='private checkpoint directory')
    p.add_argument('--steps', type=int, default=1200, help='iteration cap per stage')
    p.add_argument('trials', nargs='*', type=int, help='distinct IDs 0..23. Omit to test only.')
    args = p.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    lib = build(out)
    control(lib)
    for trial in dict.fromkeys(args.trials):
        run(out, lib, trial, args.steps)


if __name__ == '__main__':
    main()

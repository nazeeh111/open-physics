"""Independent numerical controls, with no instrument imports.

Contract density matrices in the forward direction, evaluate spin swaps,
then recompute the field comparisons using ordinary trigonometry. The
integer proof is in tools.two_fields. These diagnostics do not replace it.
"""
import json
from math import sin, cos, pi, log
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def stationary_cell(rec):
    A, B = np.array(rec["emitters"], float)/rec["scale"]
    d = A.shape[-1]
    # Stinespring branches K[out,in], with one reset to the maximally
    # mixed memory upon failure. Indices i,j label the emitted rung.
    def emit(tensor, rho):
        eta = np.einsum("ikl,km,jmn->iljn", tensor, rho, tensor, optimize=True)
        residual = np.trace(rho)-np.trace(eta.reshape(4*d, 4*d))
        eta[0, :, 0, :] += residual*np.eye(d)/d
        return eta
    def advance(t, rho):
        return np.trace(emit(t, rho), axis1=0, axis2=2)
    basis = np.eye(d*d).reshape(d*d, d, d)
    fixed = np.stack([advance(B, advance(A, r)).ravel() for r in basis]).T
    lhs = np.vstack([fixed-np.eye(d*d), np.eye(d).ravel()])
    rhs = np.r_[np.zeros(d*d), 1.]
    x = np.linalg.lstsq(lhs, rhs, rcond=None)[0]
    rho = x.reshape(d, d)
    require(np.linalg.norm(lhs@x-rhs) < 1e-10 and
            np.linalg.eigvalsh(rho)[0] > -1e-10, "stationary memory")
    def pair(t, w, rho):
        first = emit(t, rho)
        pair = np.empty((4, 4, 4, 4))
        for i in range(4):
            for j in range(4):
                pair[i, :, j, :] = np.trace(emit(w, first[i, :, j, :]), axis1=1, axis2=3)
        return pair.reshape(16, 16)
    return .5*(pair(A, B, rho)+pair(B, A, advance(A, rho)))


def moments(r):
    require(np.linalg.eigvalsh(r)[0] > -1e-10 and abs(np.trace(r)-1) < 1e-10,
            "two-rung density matrix")
    # Direct spin permutation in the four-spin basis.
    def swap(i, j):
        return np.trace(r.reshape([2]*8).swapaxes(i, j).reshape(16, 16))
    a = (swap(0, 2)+swap(1, 3)-1)/2
    q = (1+swap(0, 1))/2
    m = sum((1-(k//4).bit_count())*p for k, p in enumerate(r.diagonal()))
    return np.array([a, q, m])


def relabel():
    """Check the alternative against the original in the same site labels."""
    for n in (8, 10, 24, 100):
        def site(i, leg):
            # First half of the original ladder runs down physical chain
            # 0 in the alternative. The second half runs down chain 1.
            return divmod(2*(i % n)+leg, n)
        def edge(x, y):
            return tuple(sorted((x, y)))
        rungs = {edge(site(i, 0), site(i, 1)) for i in range(n)}
        legs = {edge(site(i, l), site(i+1, l)) for i in range(n) for l in (0, 1)}
        dimers = {edge((k, i), (k, i+1)) for k in (0, 1) for i in range(0, n, 2)}
        second = {edge((k, i), (k, (i+2) % n)) for k in (0, 1) for i in range(n)}
        require(rungs == dimers and len(rungs) == n, "rung labels")
        require(len(legs-second) == len(second-legs) == 4, "boundary replacements")
    print("Independent-chain control: all rungs retained, four bonds replaced")


def controls():
    relabel()
    rows = np.array([moments(stationary_cell(r)) for r in
                     json.loads((HERE/"field_trials.json").read_text())])
    # Use the actual trial moments, without the printed roundings.
    print("Stationary trials (a, q, v)\n", rows)
    def gas(v):
        s = sin(pi*v)/pi
        return np.array([.5*(v*v-s*s)-s, v, v])
    def binary(x):
        return -x*log(x)-(1-x)*log(1-x)
    def audit(trials, edges, costs, C, response, actual, high):
        floors = []
        for j, (a, q, v) in enumerate(trials):
            r = response(v)
            margins = [r*(C+x)-a-q*x-y for x, y in
                       zip(edges[j:j+2], costs[j:j+2])]
            floors.append(min(margins))
        gap = np.array(floors)-np.array(actual["gap_floors"], float)
        require(np.min(floors) > 0 and gap.min() > -1e-10 and gap.max() < 5e-6,
                "transformed inequalities")
        t = q-r
        loss = 1-(binary(t)+high)/log(2)
        require(t <= float(actual["triplet_upper"])+1e-10 and
                loss >= float(actual["decrease_bits_lower"])-1e-10, "field change")
        print("Minimum gap, triplet cap, decrease", min(floors), t, loss)
    report = json.loads((HERE.parent/"reports"/"two-fields.json").read_text())
    s, v = cos(.175*pi)/pi, .35
    leg = [.5*v*v-2*s*s-2*s, .75+.25*v*v, v]
    audit([leg, leg, gas(.52), gas(.42), gas(.42), gas(.30)],
          [0, .5, .678, 1, 1.5, 2], [.899, .622, .622-.178*.406, .419, .295, .221],
          2, lambda v: .481*v, report["ideal"], 0)
    C = (.38-gas(.8)[0])/.14
    X = 14.1*1.34342+(.04+.24*binary(.03))/.14
    audit([*rows[:3], .4*rows[2]+.6*rows[3]], [0, .5, 1, 1.5],
          [.899, .622, .419, .295], C, lambda v: (6.4*1.34342*(v-.03)-.04-.12*log(4))/X,
          report["finite"], binary(.03))


if __name__ == "__main__":
    controls()

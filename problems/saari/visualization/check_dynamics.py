#!/usr/bin/env python3
"""Independent floating-point cross-check. No interval or Taylor solver is imported."""
from itertools import combinations
from pathlib import Path
from math import sin, cos, sqrt
import json

import numpy as np
from scipy.integrate import solve_ivp

here = Path(__file__).resolve().parent
p = (here / "index.html").read_text().split("const data=", 1)[1].split(";\n", 1)[0]
data = json.loads(p)
seeds = json.loads((here.parent / "checks/jets/roots.json").read_text())
a, b, c, p, q, x, y, z, w = map(float, seeds["increasing"])
m = np.array([1., 1., p, q])
pos = np.array([[0., 0., 1.], [0., 0., -1.], [a, 0., 0.], [b, c, 0.]])
vel = np.array([[x, y, 0.], [-x, -y, 0.], [0., 0., z], [0., 0., w]])
joints = list(combinations(range(4), 2))


def rhs(time, state):
    q, v = state.reshape((2, 4, 3))
    acc = np.zeros((4, 3))
    for i, j in joints:
        u = q[j]-q[i]
        field = u / np.linalg.norm(u)**3
        acc[i] += m[j]*field
        acc[j] -= m[i]*field
    return np.stack([v, acc]).reshape(-1)


def audit():
    for arr in [pos, vel]:
        arr -= m@arr / m.sum()
    t = np.linspace(0, 2, 81)
    solution = solve_ivp(rhs, (0, 2), np.stack([pos,vel]).ravel(),
                         method="DOP853", t_eval=t, max_step=0.025,
                         rtol=2e-13, atol=1e-14)
    if not solution.success or data["dt"] != 0.025:
        raise RuntimeError("integration or grid failed")
    truth = solution.y.T.reshape((-1, 2, 4, 3))
    frames = data["frames"]
    enc = np.array([[f["q"],f["v"]] for f in frames])
    np.testing.assert_array_equal(m, data["mass"])
    np.testing.assert_allclose(truth, enc, rtol=0, atol=1e-11)
    np.testing.assert_allclose(np.einsum('i,ktij->ktj',m,enc),0,rtol=0,atol=1e-12)
    coords, speeds = enc[:,0], enc[:,1]
    energy = np.sum((speeds**2).sum(axis=-1)*m,axis=-1)/2
    for i,j in joints:
        energy -= m[i]*m[j]/np.linalg.norm(coords[:,i]-coords[:,j],axis=1)
    angular = (np.cross(coords,speeds)*m[None,:,None]).sum(axis=1)
    np.testing.assert_allclose(energy-energy[0],0,atol=3e-13)
    np.testing.assert_allclose(angular-angular[0],0,atol=3e-13)
    diffs = np.array([f["delta"] for f in frames])
    if not ((np.diff(diffs)>0).all() and diffs[0]==0 and 1.12207e-9<diffs[-1]<1.12211e-9):
        raise ValueError("incorrect drift data")
    np.testing.assert_allclose(m @ (pos*pos).sum(axis=-1), data["inertia"], atol=1e-12)
    pair = np.linalg.norm(coords[:,0]-coords[:,2],axis=1)
    print("DOP853 max component disagreement", np.max(np.abs(truth-enc)))
    print("Max energy, angular spread", np.ptp(energy),np.ptp(angular,axis=0))
    print("Sampled 13 distance",pair[0],pair[40],pair[-1],"initial inertia",data["inertia"])
    omega=sqrt(1/sqrt(2)+1/4)
    for u in t:
        points=np.array([[cos(omega*u+i*np.pi/2),sin(omega*u+i*np.pi/2),0] for i in range(4)])
        for i in range(4):
            a=sum((points[j]-points[i])/np.linalg.norm(points[j]-points[i])**3 for j in range(4) if j!=i)
            np.testing.assert_allclose(a,-omega**2*points[i],rtol=0,atol=2e-15)
    print("All 81 rotating square samples satisfy the Newton equation to the test tolerance.")


if __name__ == "__main__":
    audit()

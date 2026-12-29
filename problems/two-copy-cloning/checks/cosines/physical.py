"""Numerical tests of the map from real records to the two sets of Gram matrices.

Requires NumPy. This checks the interpretation of the exact calculation.
It is independent of the search for multipliers.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import product
from pathlib import Path
from runpy import run_path
import numpy as np

here = Path(__file__).resolve().parent
code = run_path(str(here / 'blocks.py'))
cert = run_path(str(here / 'check.py'))
G = lru_cache(None)(code['G'])
W = lru_cache(None)(code['W'])
mu = code['mu']
K = code['K']
perm = code['PERM']
I = range(4)
bits = range(2)
pairs = list(product(bits, repeat=2))
sign = np.array([[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]])
E = np.eye(4)
F = sign/2
s = 5.197042499290087
d = 8/(s-1)
t = 2/s
blocks, relations, goal = code['comparison']()
data = (here / 'multipliers.txt').read_text(encoding='ascii').splitlines()
matrices = [cert['triangular'](line, len(block))
            for block, line in zip(blocks, data[:-1], strict=True)]
duals = [np.array([[float(value.lower()) for value in row] for row in A])
         for A in matrices]
rng = np.random.default_rng(17027)


def inner(a, b):
    return np.vdot(a, b).real


def close(x, y, location):
    err = np.max(np.abs(np.array(x)-y))
    if not err < 2.e-9:
        raise ArithmeticError((location, err))
    return err


def addresses(basis, size):
    return np.array([np.kron(q[:, None], np.eye(size)) for q in basis.T])


def measurement(basis, size, cosine, dense):
    inserts = addresses(basis, size)
    n = 4*size
    maps = np.zeros((2, 4, n, n))
    if dense:
        Q = np.linalg.qr(rng.normal(size=(n, n)))[0]
        for i in I:
            R = Q[:, i::4]
            maps[1, i] = R @ R.T
        return maps
    # Match some private directions exactly. Rotate the others between
    # disjoint pairs of addresses. The bases used at the two tests differ.
    V = np.array([J @ np.linalg.qr(rng.normal(size=(size, size)))[0] for J in inserts])
    for k in range(size):
        if k == 0:
            for i in I:
                maps[0, i] += np.outer(V[i, :, k], V[i, :, k])
            continue
        for i, j in rng.permutation(4).reshape(2, 2):
            a = cosine if k==1 else rng.uniform(0., cosine)
            b = np.sqrt(1-a*a)
            u, v = V[i, :, k], V[j, :, k]
            maps[1, i] += np.outer(a*u+b*v, a*u+b*v)
            maps[1, j] += np.outer(-b*u+a*v, -b*u+a*v)
    close(maps.sum(axis=(0, 1)), np.eye(n), 'sum of projections')
    return maps


def sample(p, q, cosine, dense):
    def one(basis):
        left = measurement(basis, p, cosine, dense)
        right = measurement(basis, q, cosine, dense)
        a = rng.normal(size=(4, 4*p, 4*q))
        arr = left.sum(0) @ a @ right.sum(0)
        return arr / np.linalg.norm(arr), left, right
    return one(E), one(F)


def lower():
    c = (E[:, 2]+E[:, 3])/np.sqrt(2)
    def build(base):
        slots = np.zeros((2, 4, 4, 4))
        for i in I:
            u = base[:, i]
            slots[int(i >= 2), 0 if i >= 2 else i] += np.outer(u, u)
        ar = slots[0].copy()
        u = base @ c
        ar[0] += t*np.outer(u, u)
        return ar, slots, slots
    return build(E), build(F)


def reverse(data):
    X, a, b = data
    return X.transpose(0, 2, 1), b, a


def calculate(X, Y, restricted, optimum=False):
    obs = defaultdict(list)
    def put(form, value):
        (key, weight), = form.items()
        if weight != 1:
            raise ArithmeticError('expected a single entry')
        obs[key].append(value)

    def basis(data, axes, right):
        A, P, Q = data
        h, k = A.shape[1]//4, A.shape[2]//4
        left, other = addresses(axes, h), addresses(axes, k)
        a = left @ left.transpose(0, 2, 1)
        b = other @ other.transpose(0, 2, 1)
        labels = {}
        parts = {}
        components = {}
        for x, f in pairs:
            value = P[x] @ A @ Q[f]
            outer = (f, x) if right else (x, f)
            labels[outer] = value
            for i, j in pairs:
                part = (np.eye(4*h) - a if i else a) @ value @ (np.eye(4*k) - b if j else b)
                if not right and i<=x and j<=f:
                    put(mu(x, f, i, j), inner(part, part))
            for r, w in product(I, repeat=2):
                if (r and not outer[0]) or (w and not outer[1]):
                    continue
                ix = np.arange(4) ^ (r ^ w)
                components[outer, r, w] = (left[ix ^ (w if right else r)].transpose(0, 2, 1)
                                           @ value[ix] @ other[ix ^ (r if right else w)])
        for i, j in pairs:
            part = (np.eye(4*h) - a if i else a) @ A @ (np.eye(4*k) - b if j else b)
            parts[i, j] = part
        def reduced(Z, first):
            if first:
                M = np.sum(left.transpose(0, 2, 1) @ Z, axis=0)
                return M.reshape(h, 4, k).transpose(1, 0, 2)
            return np.sum(Z @ other, axis=0).reshape(4, h, k)
        U = reduced(parts[0, 0], True)
        V = reduced(parts[0, 1], True)
        T = reduced(parts[1, 0], False)
        return labels, components, parts, U, V, T, a, b, other

    def read(A, B, e, f):
        xl, x, parts, U, V, T, al, ar, _ = basis(A, e, False)
        yl, y, other, R, S, D, bl, br, ins = basis(B, f, True)
        X, P, _ = A
        Y, _, Q = B
        obs['v',].append(inner(V,V))
        obs['u',].append(inner(T,T))
        obs['w',].append(inner(V,T))
        obs['VV',].append(inner(V,D))
        obs['TT',].append(inner(T,S))
        for a,b,c,h in product(bits, repeat=4):
            put(K(a,b,c,h), sum(sign[i,j]*inner(parts[a,c][i], other[h,b][j])
                                for i,j in product(I, repeat=2)))
        fx = {key: np.einsum('vu,uab->vab', sign/2, z) for key,z in x.items()}
        for (l,r,i),Z in fx.items():
            for (m,p,j),M in fx.items():
                put(G('D',l,r,i,m,p,j), inner(Z,M))
            for (m,p,j),M in y.items():
                put(G('B',l,r,i,m,p,j), inner(Z,M))
        for a,b in pairs:
            rows = {}
            for g,k in pairs:
                if k<=g:
                    left = xl[a,g] @ (np.eye(ar.shape[-1])-ar if k else ar)
                    right = (np.eye(bl.shape[-1])-bl if k else bl) @ yl[b,g]
                    for h in range(b+1):
                        rows[0,g,k,h] = np.array([left[i] @ (br[j] if h else np.eye(br.shape[-1]))
                                                  @ Q[b,j] for i,j in product(I, repeat=2)])
                    for h in range(a+1):
                        rows[1,g,k,h] = np.array([sign[i,j]*P[a,i]
                                                  @ (al[i] if h else np.eye(al.shape[-1])) @ right[j]
                                                  for i,j in product(I, repeat=2)])
            for r, L in rows.items():
                for w, M in rows.items():
                    put(W(a,b,r,w), inner(L,M))
        theta = ins.transpose(0,2,1) @ Q[0] @ ins
        for v in I:
            seq = {}
            for (l,r,i),Z in fx.items():
                key = l,r,int(i!=0)
                seq[key] = seq.get(key,0) + sign[i,v]*Z[np.arange(4)^v] @ theta
            for (l,r,a),L in seq.items():
                for (m,p,b),M in seq.items():
                    key = min((h[v], *sorted(((l,h[r],a),(m,h[p],b)))) for h in perm)
                    obs['C', *key].append(inner(L,M))
        mass = inner(X,X) + inner(Y,Y)
        jprod = sum(sign[i,j]*inner(X[i],Y[j]) for i,j in product(I, repeat=2))
        ZL, ZR = U+V+R+S, U+T+R+D
        delta = sum(inner(z,z) for z in (parts[0,1], parts[1,0], other[0,1], other[1,0], U-R))
        direct = mass,jprod,(inner(ZL,ZL)+inner(ZR,ZR))/2,inner(ZL-ZR,ZL-ZR),delta
        # Evaluate the Bell row with the minimizing endpoint inputs.
        q = 2*(s*ZL+ZR)/(s*s-1)
        r = 2*(ZL+s*ZR)/(s*s-1)
        a, b = X.shape[1]//4, X.shape[2]//4
        left = np.einsum('im,ajb->imajb', E, q.transpose(1,0,2))/2
        right = np.einsum('ij,mab->imajb', E, r)/2
        branches = np.einsum('li,iuv->luv', e, X) + np.einsum('lj,juv->luv', f, Y)
        output = (left+right).reshape(4,4*a,4*b) + branches
        n = mass+inner(q,q)+inner(r,r)
        cost = s*mass - 4*jprod - d*direct[2] + d*direct[3]/(2*(s+1))
        close((4+s)*n-4*inner(output,output), cost, 'Bell contraction')
        if optimum:
            close(cost, 0., 'attainment')
        return direct

    raw = read(X,Y,E,F)
    for A,B,e,f in [(reverse(X),reverse(Y),E,F),(Y,X,F,E),(reverse(Y),reverse(X),F,E)]:
        close(read(A,B,e,f), raw, 'reordering')
    record = {key:np.mean(values) for key,values in obs.items()}
    def value(form):
        return sum(float(c)*record[k] for k,c in form.items())
    worst = max(close(value(rel), 0., 'relation') for rel in relations)
    worst = max(worst, close([value(g) for g in goal], raw, 'scalar terms'))
    sums = []
    for i,(A,B) in enumerate(zip(blocks,duals,strict=True)):
        M = np.array([[value(form) for form in row] for row in A])
        if restricted or i not in (6,7,8,10,13):
            if not np.linalg.eigvalsh(M)[0] > -1.e-10:
                raise ArithmeticError(('bad Gram matrix', i))
        sums.append(inner(M,B))
    cost = s*raw[0]-4*raw[1]-d*raw[2]+d*raw[3]/(2*(s+1))
    worst = max(worst, close(sum(sums),cost-raw[4]/2000,'certificate'))
    return worst, min(sums)


if __name__ == '__main__':
    values = [calculate(*lower(),True,True)]
    above = 0
    for p,q in [(2,2),(2,3),(3,2),(3,4)]:
        for a,dense in [(0.,False),(.4,False),(.5,False),(.85,False),(.9,True)]:
            result = calculate(*sample(p,q,a,dense),a<=.5)
            values.append(result)
            above += int(a>.5 and result[1]<-1.e-8)
    if not above:
        raise ArithmeticError('missing a negative angular term')
    print(len(values), 'record pairs, four orientations each')
    print('largest absolute error', max(v[0] for v in values))
    print(above, 'negative angular tests outside the hypotheses')

"""Independent verifier for simultaneous Pauli checks.

Only integer arithmetic and the standard library. Build a Pauli quotient
directly from the physical check patterns. Test every binary generator,
then fold *ordinary 1024-component* quadratic forms. No block decomposition
or numerical matrix routine is used.
"""
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
import sys


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


cases = [(0,1,2,2,2), (0,0,1,2,4), (0,1,1,1,4),
         (0,0,0,1,6), (1,0,1,1,4), (1,0,0,0,6)]
N = 1 << 10
parity = [1-2*(x.bit_count() % 2) for x in range(N)]


def structures():
    possible = set()
    for a,b,c,d in product(range(8), repeat=4):
        u = 7-a-b-c-d
        if u < 0 or d % 2:
            continue
        if min(a+b, b+c, c+a) + d >= 5:
            possible.add((u, *sorted((a,b,c)), d))
    require(possible == set(cases), 'check types')


def comm(p,q):
    return (-1)**sum(a and b and a!=b for a,b in
                    ((p >> (2*i) & 3, q >> (2*i) & 3) for i in range(7)))


def weight(p):
    return sum(bool(p >> (2*i) & 3) for i in range(7))


def canonical(case):
    def word(letters):
        v = [x for x,n in zip(letters,cases[case]) for _ in range(n)]
        return sum(x << (2*i) for i,x in enumerate(v))
    p = word((0,3,0,3,3))
    q = word((0,0,3,3,1))
    S = (0,p,q,p^q)
    require(comm(p,q) == 1 and min(map(weight,S[1:])) >= 5, 'checks')
    H = [v for v in range(1 << 14)
         if comm(p,v)==comm(q,v)==1 and v==min(v^s for s in S)]
    require(len(H)==N, 'centralizer quotient')
    en = [H[1 << k] for k in range(10)]
    masks = [sum((comm(x,y)<0) << k for k,y in enumerate(en)) for x in H]
    low = [min(weight(v^s) for s in S)<=2 for v in H]
    require(len(set(masks))==N, 'symplectic form')
    for i,v in enumerate(H):
        q = 0
        for k in range(10):
            if i >> k & 1:
                q ^= en[k]
        require(q==v, 'linear section')
    return masks,low


def symmetry(data,masks,low):
    gens = []
    for row in data['gen']:
        require(len(row)==10 and all(type(x) is int and 0<=x<N for x in row),
                'binary map')
        g = [0]
        for x in row:
            g += [y^x for y in g]
        require(len(set(g))==N and all(low[g[i]]==low[i] for i in range(N)),
                'permutation of test set')
        for j in range(10):
            for k in range(10):
                require(parity[masks[row[j]] & row[k]]==parity[masks[1<<j] & (1<<k)],
                        'commutation')
        gens.append(g)
    require(len(data['tau'])==10 and all(type(t) is int and abs(t)==1
                                          for t in data['tau']), 'spin signs')
    tau = [1]
    for j,t in enumerate(data['tau']):
        tau += [t*u*parity[x & masks[1 << j]] for x,u in enumerate(tau)]
    return gens,tau


def classes(gens,masks):
    # m(x,y) is zero for an anticommuting pair and otherwise constant
    # on permutations of (x,y,x+y) and the orbits of the supplied maps.
    idx = [[-1]*N for _ in range(N)]
    n = 0
    for i in range(N):
        for j in range(i,N):
            if idx[i][j]>=0 or parity[masks[i] & j]<0:
                continue
            todo = [(i,j)]
            while todo:
                x,y = todo.pop()
                if idx[x][y]>=0:
                    require(idx[x][y]==n, 'inconsistent class')
                    continue
                z = x^y
                idx[x][y]=idx[y][x]=idx[x][z]=idx[z][x]=idx[y][z]=idx[z][y]=n
                for g in gens:
                    if idx[g[x]][g[y]]<0:
                        todo.append((g[x],g[y]))
            n += 1
    return idx,n


def walsh(row):
    u = list(row)
    h = 1
    while h<N:
        for base in range(0,N,2*h):
            for i in range(base,base+h):
                j = i+h
                u[i],u[j] = u[i]+u[j],u[i]-u[j]
        h *= 2
    return u


def gram(rows,other=None):
    # Repeated rows occur frequently and are evaluated just once.
    if other is None:
        other = rows
    a = list(dict.fromkeys(rows))
    b = list(dict.fromkeys(other))
    ai = {r:i for i,r in enumerate(a)}
    bi = {r:i for i,r in enumerate(b)}
    G = [[sum(x*y for x,y in zip(u,v)) for v in b] for u in a]
    return [ai[r] for r in rows],[bi[r] for r in other],G


def evaluate(data,masks,low,tau,idx,n):
    coeff = [0]*(n+1)  # -1 is reserved for zero moments
    count = Counter()
    plain = []
    tterms = {'A':[], 'C':[]}
    for mode,labels,values in data['tests']:
        if mode=='s':
            require(0<=labels<N and type(values) is int,'square')
            coeff[idx[labels][labels]] += 1024*values**2
            count['s'] += 1
            continue
        require(mode in 'ABC' and len(mode)==1 and len(labels)==N and
                all(type(x) is int and 0<=x<len(values) for x in labels), 'test data')
        k = len(values[0])
        require(k>0 and all(len(r)==k and all(type(x) is int for x in r)
                            for r in values), 'integer vectors')
        v = [tuple(values[j]) for j in labels]
        count[mode] += k
        if mode in 'AC':
            tterms[mode].append(gram(v))
        if mode in 'BC':
            ft = list(zip(*(walsh(c) for c in zip(*v))))
            u = [ft[h] for h in masks]
            if mode=='B':
                plain.append((1, *gram(u)))
            else:
                plain.extend([(-3,*gram(u)),(-3072,*gram(v)),(64,*gram(v,u))])
    for c,ii,jj,G in plain:
        for x,i in enumerate(ii):
            h = G[i]
            for a,j in zip(idx[x],jj):
                coeff[a] += c*h[j]
    for mode,terms in tterms.items():
        if not terms:
            continue
        for x in range(N):
            row = [0]*N
            for ii,jj,G in terms:
                for b,j in enumerate(jj):
                    row[b] += G[ii[b^x]][j]
            w = walsh(row)
            if mode=='A':
                for y,a in enumerate(idx[x]):
                    coeff[a] += 32*tau[x^y]*w[masks[y]]
            else:
                for y,a in enumerate(idx[x]):
                    coeff[a] += 256*w[masks[y]]
    for x,y,c in data['eq']:
        require(0<=x<N and 0<=y<N and low[x], 'detection support')
        c = int(c)
        coeff[idx[x][y]] -= 32*c
        for p,a in enumerate(idx[x^y]):
            coeff[a] += 3*c*parity[p & masks[x]]
    require(idx[0][0]==0, 'normalization')
    rest = sum(map(abs,coeff[1:-1]))
    require(coeff[0]+rest<0, (coeff[0],rest))
    return dict(count),len(data['eq']),coeff[0],rest


def verify(case):
    base = Path(__file__).resolve().parent
    data = json.loads((base/('fixed'+str(case)+'.json')).read_text())
    masks,low = canonical(case)
    gens,tau = symmetry(data,masks,low)
    idx,n = classes(gens,masks)
    result = evaluate(data,masks,low,tau,idx,n)
    print('Verified',cases[case],sum(low),'detected classes,',n,'moments,',
          *result,flush=True)


if __name__=='__main__':
    structures()
    for case in (map(int,sys.argv[1:]) if len(sys.argv)>1 else (0,1,2,4)):
        verify(case)

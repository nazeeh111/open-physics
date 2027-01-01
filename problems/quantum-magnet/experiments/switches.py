"""Exact checks of the local-switch obstruction in paper/program.tex.

The binary symplectic implementation and dense complex matrices use different
representations. Only --record changes runs/switches.json.
"""
from __future__ import annotations
import argparse
import hashlib
from itertools import product
import json
from pathlib import Path

import numpy as np

THIS = Path(__file__).resolve()
N = 2
D = 1 << N
LABELS = range(D*D)


def parity(x,y):
    return (((x>>N)&y) ^ ((y>>N)&x)).bit_count() % 2


def span(x):
    s = {0}
    for a in x:
        s.update({w ^ a for w in s})
    return tuple(sorted(s))


def commuting_subspaces():
    subspaces = {(0,)}
    for _ in range(N):
        for s in sorted(subspaces):
            for v in LABELS:
                if all(not parity(w,v) for w in s):
                    subspaces.add(span([*s,v]))
    return sorted(subspaces)


def move(x,p,q):
    return x ^ (p ^ q if parity(x,p^q) else 0)


def align(A,B):
    chosen = list(A)
    gates = []
    for q in B:
        for p in chosen:
            if parity(p,q):
                chosen = [move(x,p,q) for x in chosen]
                gates.append((p,q))
                break
    return tuple(gates)


def apply(gates,v):
    for p,q in gates:
        v = move(v,p,q)
    return v


def restriction(A,U):
    mask = U*(1+D)
    return [v for v in LABELS if v & ~mask == 0 and all(not parity(v,x) for x in A)]


def matrix_test():
    I = np.eye(2,dtype=complex)
    X = np.array([[0,1],[1,0]],dtype=complex)
    Z = np.diag([1.,-1.])
    P = {}
    for x in LABELS:
        p = np.eye(1)
        for i in range(N):
            a,b = (x >> i)&1,(x >> (i+N))&1
            p = np.kron(p,(1j**(a*b))*((X if a else I) @ (Z if b else I)))
        P[x] = p
    tests = 0
    for p,q in product(LABELS,repeat=2):
        if not parity(p,q):
            continue
        v = (P[0]+P[q]@P[p])/np.sqrt(2.)
        assert np.linalg.norm(v@P[p]@v.conj().T-P[q])<1e-13
        for z in LABELS:
            actual = v@P[z]@v.conj().T
            target = P[move(z,p,q)]
            assert min(np.linalg.norm(actual-s*target) for s in (-1,1))<1e-13
            tests += 1
    return tests


def compute():
    spaces = commuting_subspaces()
    assert len(spaces)==31
    tables = {}
    pairs = fixed = disjoint = 0
    for a,b in product(spaces,repeat=2):
        g = align(a,b)
        tables[a,b] = [apply(g,x) for x in LABELS]
        assert len(g)<=N and len(set(tables[a,b]))==len(LABELS)
        assert all(not parity(tables[a,b][x],q) for x in a for q in b)
        assert all(tables[a,b][x]==x for x in set(a)&set(b))
        pairs += 1
        fixed += sum(tables[a,b][x]==x for x in set(a)&set(b))
        for support in (1,2):
            # Simulate a true one-qubit edit in a two-qubit environment by
            # retaining the shared nonlocal constraints.
            C = sorted(set(a)&set(b))
            local = support*(1+D)
            F = span(C+[x for x in a if not x & ~local])
            H = span(C+[x for x in b if not x & ~local])
            edit = align([x for x in F if not x & ~local],[x for x in H if not x & ~local])
            assert all(not (p|q) & ~local for p,q in edit)
            assert all(apply(edit,y)==y for y in C)
            assert all(not parity(apply(edit,y),z) for y in F for z in H)
            disjoint += 1

    # Test the induction when older entries need only commute with an
    # intermediate list, even when ranks differ. Check the witness pair.
    stuck = witnesses = triples = 0
    for a,b,c in product(spaces,repeat=3):
        g,h = tables[a,b],tables[b,c]
        central = restriction(b,D-1)
        failures = [(g[x],h.index(y)) for x in a for y in c if parity(h[g[x]],y)]
        triples += 1
        if failures:
            stuck += 1
            for x,y in failures:
                assert x in central and y in central and parity(x,y)
                witnesses += 1
    assert 0 < stuck < triples
    # X on one site, idle, Z there. Commuting adjacent presentations alone
    # cannot prove transitive compatibility.
    assert not align((1,),()) and not align((),(D,)) and parity(1,D)
    assert not parity(apply(align((1,),(D,)),1),D)
    return dict(sources={THIS.name:hashlib.sha256(THIS.read_bytes()).hexdigest()},
                isotropic=len(spaces), pairs=pairs, fixed=fixed, local_tests=disjoint,
                triples=triples, failures_of_direct_propagation=stuck,
                verified_witness_pairs=witnesses, matrix_conjugations=matrix_test())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record',action='store_true')
    args = parser.parse_args()
    path = THIS.parents[1]/"runs"/"switches.json"
    result = compute()
    if args.record:
        path.write_text(json.dumps(result,indent=2)+"\n")
    else:
        assert result == json.loads(path.read_text()), 'data changed'
    print(result)


if __name__=='__main__':
    main()

"""Recheck the recorded numerical minimum with the Python standard library.

This reports floating-point defects. It cannot certify a code.
"""
from hashlib import sha256
from itertools import product
import json
from math import isclose, isfinite
from pathlib import Path
from struct import pack


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def metrics(X):
    sums = [0.]*4
    errors = {}
    for letters in product('IXYZ',repeat=7):
        w = 7-letters.count('I')
        if w>3:
            continue
        xm = sum(1<<i for i,p in enumerate(letters) if p in 'XY')
        zm = sum(1<<i for i,p in enumerate(letters) if p in 'YZ')
        start = 1j**letters.count('Y')
        M = [[0j]*3 for _ in range(3)]
        for b,row in enumerate(X):
            t = -start if (b & zm).bit_count()%2 else start
            for j,z in enumerate(X[b^xm]):
                a = t*z.conjugate()
                if w==3:
                    M[j][j] += a*row[j]
                else:
                    for q,u in enumerate(row):
                        M[j][q] += a*u
        if not w:
            require(max(abs(M[i][j]-(i==j)) for i in range(3) for j in range(3))<1.e-12,
                    'normalization')
            continue
        r = sum(M[j][j] for j in range(3))/3
        require(abs(r.imag)<1.e-12,'nonreal mean')
        sums[w] += r.real**2
        if w<=2:
            errors[''.join(letters)] = sum(abs(z-(r if i==j else 0))**2
                                           for i,row in enumerate(M) for j,z in enumerate(row))
    require(len(errors)==210,'Pauli count')
    return errors,sums[1:]


def main():
    root = Path(__file__).resolve().parent
    report = json.loads((root/'observations.json').read_text())
    files = [root/'explore.py',root/'score.cpp',root.parent/'checks'/'one.txt',
             root.parent/'checks'/'two.txt']
    require(sha256(b'\0'.join(p.read_bytes() for p in files)).hexdigest()==report['source_sha256'],
            'generator inputs changed')
    stages = report['stages']
    require(sorted((s['trial'],s['stage']) for s in stages)==list(product(range(24),range(4))),
            'stage coverage')
    for s in stages:
        require(all(isfinite(x) for x in [s['F'],s['objective'],s['maximum'],s['gradient'],*s['A']])
                and 0<s['maximum']<=s['F']<=210*s['maximum']+1.e-10,'invalid diagnostic')
    best = min(stages,key=lambda s:s['F'])
    record = report['best']
    require(all(best[k]==record[k] for k in ('trial','stage')),'wrong minimum')
    X = [[complex(*z) for z in row] for row in record['V']]
    require(len(X)==128 and all(len(row)==3 for row in X),'matrix size')
    raw = b''.join(pack('<dd',z.real,z.imag) for row in X for z in row)
    require(sha256(raw).hexdigest()==best['sha256'],'matrix digest')
    err,A = metrics(X)
    total = sum(err.values())
    largest = max(err,key=err.get)
    for x,y in zip([total,err[largest],*A],[best['F'],best['maximum'],*best['A']]):
        require(isclose(x,y,rel_tol=1.e-10,abs_tol=1.e-11),'metric mismatch')
    print('Checked 96 stage records. Recomputed all 210 defects on the best saved matrix.')
    print('Trial',best['trial'],'stage',best['stage'],'total squared defect',total)
    print('Largest failed test',largest,'squared defect',err[largest])
    print('This numerical matrix fails the code conditions.')


if __name__=='__main__':
    main()

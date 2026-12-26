"""Boundary cases, corrupted certificates and exact physical controls."""
from copy import deepcopy
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
import rows
from run import require


def reject(test, reason):
    try:
        test()
    except (ValueError, ArithmeticError) as error:
        require(reason in str(error), ('unexpected rejection',str(error)))
    else:
        raise ArithmeticError('accepted a damaged input, expected '+reason)


def steane():
    # Unnormalized columns of the seven-qubit distance-three qubit code.
    H = {i^j^k for i,j,k in product((0,15),(0,51),(0,85))}
    V = [H,{127^x for x in H}]
    seen = 0
    for f,g in product(rows.MASK,repeat=2):
        if (f|g).bit_count()>2:
            continue
        A = [[sum((-1)**((x&g).bit_count()) for x in a if x^f in b) for b in V] for a in V]
        expected = [[0,0],[0,0]] if f|g else [[8,0],[0,8]]
        require(A==expected, (f,g,A))
        seen += 1
    require(seen==211,'missing shifts')
    S = tuple(sorted(H))
    E = rows.equations(S)
    R = rows.zeroes(S,E,set(rows.POINTS),[])
    require(set(V[1])==R, 'second column should remain after cross tests')
    require(len(R)<16, 'the third column must fail')
    return S


def main():
    data = json.loads((ROOT/'steps.json').read_text())
    S = steane()
    require(rows.check(S,data)=='size','simplex support')
    reject(lambda: rows.check(S[:-1]+(S[0],),data),'bad support')
    reject(lambda: rows.zeroes(S,[],set(rows.POINTS),[S[0]]),'invalid chart')
    reject(lambda: rows.direction(
        S,[],set(rows.POINTS),[None,[],[0]*28]),'wrong functional')
    for i in (0,1):
        for mode in ('scale','labels','coefficient','null'):
            d = deepcopy(data)
            r = d['last'][i]
            if mode=='scale':
                r[0] = 0
                reason = 'incorrect target'
            elif mode=='labels':
                r[1][1] += 1
                reason = 'incorrect target'
            elif mode=='coefficient':
                r[2][0][2][0] = 10000
                reason = 'positive on residual set'
            else:
                for v in r[2]:
                    v[2] = [0]*29
                reason = 'ratio inequality'
            reject(lambda: rows.check(rows.SPECIAL,d),reason)
    for joint in (False,True):
        k = next(k for k,v in data['strict'].items() if (len(v)>1)==joint)
        T = tuple(map(int,k.split(',')))
        require(rows.check(T,data)=='diagonal','strict control')
        d = deepcopy(data)
        for r in d['strict'][k]:
            r[2]=[0]*29
        reject(lambda: rows.check(T,d),'missing positive term')
        d['strict'][k][0][2][0]=1
        reject(lambda: rows.check(T,d),'positive on residual set')
    print('Steane pair passes 210 errors and identity. Rejected 15 damaged inputs.')


if __name__=='__main__':
    main()

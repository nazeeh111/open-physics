"""Direct integer tests for two intentionally incomplete isometries.

Run with no arguments to verify both 128-by-3 sign tables, all 210
compressions, and their four-column extensions. --require-full one or
--require-full two fails if that candidate misses even one equation.
The leftmost printed Pauli acts on bit zero of the row number.
"""
from argparse import ArgumentParser
from itertools import product
from pathlib import Path


graphs={
    "one": (((1,2),(0,3),(2,3),(0,4),(1,4),(0,5)),71,88),
    "two": (((0,5),(5,2),(2,3),(3,4),(4,1),(1,6),(6,0)),55,79),
}


def signs(key):
    edges,b,c=graphs[key]
    def entry(x,t):
        k=(x&t).bit_count()+sum((x>>i)&(x>>j)&1 for i,j in edges)
        return 1-2*(k%2)
    return [[entry(x,t) for t in (0,b,c,b^c)] for x in range(128)]


def compress(W,E):
    # Every matrix here is real. Entries are computed as integers, with
    # a global factor i for odd numbers of Y operators returned separately.
    n=len(W[0])
    A=[[0]*n for _ in range(n)]
    m=E.count('Y')
    for x,row in enumerate(W):
        y=x
        phase=(-1)**(m//2)
        for i,p in enumerate(E):
            if p in 'XY':
                y^=1<<i
            if p in 'YZ' and x>>i&1:
                phase=-phase
        for a,b in product(range(n),repeat=2):
            A[a][b]+=W[y][a]*row[b]*phase
    return m%2,A


def identity(n):
    return [[128*int(i==j) for j in range(n)] for i in range(n)]


def verify(W):
    if len(W)!=128 or not W[0]:
        raise ValueError('128 nonempty rows required')
    n=len(W[0])
    if any(len(row)!=n or any(type(x) is not int or abs(x)!=1 for x in row)
           for row in W):
        raise ValueError('rectangular sign matrix required')
    if compress(W,'IIIIIII')!=(0,identity(n)):
        raise ValueError('not an isometry after normalization')
    count=0
    failures={}
    nonzero={}
    for E in map(''.join,product('IXYZ',repeat=7)):
        if E.count('I') not in (5,6):
            continue
        count+=1
        phase,A=compress(W,E)
        if any(A[i][j]!=(A[0][0] if i==j else 0) for i,j in product(range(n),repeat=2)):
            failures[E]=(phase,A)
        elif A[0][0]:
            nonzero[E]=(phase,A)
    if count!=210:
        raise ValueError('Pauli count')
    return failures,nonzero


def test(key,require_full=False):
    full=signs(key)
    table=Path(__file__).with_name(key+'.txt').read_text()
    W=[list(map(int,line.split())) for line in table.splitlines()]
    if W!=[r[:3] for r in full]:
        raise ValueError('sign table does not match formula')
    for M in (W,full):
        n=len(M[0])
        bad,good=verify(M)
        if require_full and bad:
            raise ValueError('nonscalar compression for '+','.join(bad))
        if key=='one':
            E='IIIIIIX'
            target=[[128*(1 if i in (0,3) else -1)*int(i==j)
                     for j in range(n)] for i in range(n)]
            expected={'ZIIIIXI':(0,identity(n))}
        else:
            E='IXXIIII'
            target=[[128*int(i+j==3) for j in range(n)] for i in range(n)]
            expected={}
        if bad!={E:(0,target)} or good!=expected:
            raise ValueError((bad,good))
        print(key, '128 x', n, 'isometry. Passed 209/210. Failed', E,
              'with numerator', target, 'nonzero scalar tests',list(good))


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--require-full',choices=tuple(graphs))
    key=parser.parse_args().require_full
    if key is None:
        for name in graphs:
            test(name)
    else:
        test(key,True)

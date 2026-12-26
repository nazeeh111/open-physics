"""Second calculation with signed Pauli operators and descending pivots.

A file of representatives is checked for completeness separately by
count.cpp. Each row contains one support as a list of decimal indices.
This code shares no imports with the matrix-unit implementation.
"""
import sys
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path

CUBE = range(128)
BITS = tuple(2**k for k in range(7))
DIAG = (0,) + BITS + tuple(a+b for a,b in combinations(BITS,2))
PAULIS = [(f,g) for f in CUBE for g in CUBE if (f|g).bit_count() <= 2]

def check(value, reason):
    if not value:
        raise ArithmeticError(reason)


def sign(g, i):
    return 1-2*((g&i).bit_count() % 2)


def diff(a, b, i):
    """Remove column i of a, using b. Keep a primitive integer row."""
    x, y = b[i], a[i]
    d = gcd(x,y)
    x //= d
    y //= d
    c = {j: x*t for j,t in a.items()}
    for j,t in b.items():
        c[j] = c.get(j,0)-y*t
        if c[j] == 0:
            del c[j]
    if c:
        d = gcd(*c.values())
        if d != 1:
            c = {j: t//d for j,t in c.items()}
    return c


def solve(matrix):
    # Insert rows in increasing order of length and use the largest
    # surviving column as pivot. Back reduction exposes all unit rows.
    table = {}
    for a in sorted(matrix, key=len):
        while a:
            i = max(a)
            if i not in table:
                table[i] = a
                break
            a = diff(a,table[i],i)
    for i in sorted(table):
        for j in sorted(table[i].keys() & table.keys()):
            if j < i and j in table[i]:
                table[i] = diff(table[i],table[j],j)
    return table


def forced(matrix):
    return {i for i,t in solve(matrix).items() if len(t)==1}


def affine(S):
    # Maximal pivot order with negated labels selects the first
    # lexicographic basis, independently of the input row order.
    spans = solve([{ -x: sign(g,x) for x in S} for g in (0,)+BITS])
    return {-i for i in spans}


def constraints(S):
    return [[(x, x^f, sign(g,x)) for x in S] for f,g in PAULIS]


def allowed(S,B):
    Y=set(CUBE)
    for a,b in combinations(BITS,2):
        for target in (0,a,b,a+b):
            U={t for t in Y if t&(a+b)==target}
            if U.isdisjoint(S):
                Y-=U
    if len(B)<8:
        Y={t for t in Y if len(affine(set(S)|{t}))==len(B)}
    return Y


def trim(S,Y,E,B,bound):
    while len(Y)>=bound:
        blocks=[{(t, -1 if x in B else x): v for x,t,v in row if t in Y}
                for row in E]
        kill={t for t,g in forced(blocks)}
        kill|=forced([{t:sign(g,t) for t in Y} for g in DIAG])
        if not kill:
            break
        Y-=kill
    return Y


def last(S,Y):
    check(S==(0,7,25,30,106,109,115,116),'unexpected class')
    A={s^96 for s in S}
    B={s^97 for s in S}
    check(A.isdisjoint(B) and A|B==Y,'unexpected residual')
    check(len(affine(S))==7,'affine rank')
    rows=[{x:sign(g,x) for x in Y} for g in DIAG]
    # Reconstruct the two patterns by the reduced rows, without
    # using the relations written down in the article.
    system=solve(rows)
    free=Y-set(system)
    check(free=={10,96},'free indices')
    for t,row in system.items():
        b=96 if t>=64 else 10
        check(set(row)=={b,t},'unexpected dependence')
        check(row[b]==(-1 if t in A else 1)*row[t],'incorrect sign')
    # Signed two-bit flips on the required support admit the linking row.
    base=[{(x,y):v for x,y,v in g if y in Y and x^y==10} for g in constraints(S)]
    extra={(0,10):1,(116,126):1}
    check(len(solve(base))==len(solve(base+[extra])),'linking row')
    check(len(solve([{x:sign(g,x) for x in A}
                     for f,g in PAULIS if f==1]))==len(A)==8,'one-bit spanning')


def inspect(S):
    B=affine(S)
    Y=allowed(S,B)
    E=constraints(S)
    choices=[B]
    if len(S)==14:
        U={0,7,25,30,42,45,52,76}
        if U<=set(S) and len(affine(U))==len(U)==len(B):
            choices.append(U)
    for U in choices:
        Y=trim(S,Y,E,U,2*len(B))
        if len(Y)<2*len(B):
            return 'dimension'
        if any(not any((t^s)&(i+j)==0 for t in Y)
               for s in S for i,j in combinations(BITS,2)):
            return 'cell'
        A=forced([{x:sign(g,x) for x in set(S)|Y} for g in DIAG])
        if (A & set(S))-Y:
            return 'diagonal'
    last(S,Y)
    return 'exceptional'


def main(path):
    groups=Counter()
    check(len(PAULIS)==211,'error count')
    H=set()
    for line in Path(path).read_text().splitlines():
        S=tuple(map(int,line.split()))
        check(len(S)==len(set(S)) and S==tuple(sorted(S)) and
              1<=len(S)<=16 and S[0]==0 and S[-1]<128,'support')
        check(all((x^y).bit_count()>=3 for x,y in combinations(S,2)), 'distance')
        if len(S)==16:
            check(not H,'second Hamming representative')
            H=set(S)
            continue
        groups[inspect(S)]+=1
        if sum(groups.values())%200==0:
            print(sum(groups.values()),dict(groups),flush=True)
    check(sum(groups.values())==1329 and
          groups['exceptional']==1 and len(H)==16,'count')
    check(all(x^y in H for x in H for y in H),'linearity')
    print('Signed checks complete',dict(groups))


if __name__=='__main__':
    main(sys.argv[1])

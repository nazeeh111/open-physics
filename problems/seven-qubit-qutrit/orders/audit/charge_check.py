"""Independent exact check. No imports from the paper or its checkers."""
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product


def reduce_rows(a, n):
    """Rational row echelon basis. Leave augmented columns after n."""
    a = [list(map(Q, row)) for row in a]
    piv = []
    for j in range(n):
        i = len(piv)
        k = next((k for k in range(i,len(a)) if a[k][j]), None)
        if k is None:
            continue
        a[i], a[k] = a[k], a[i]
        v = a[i][j]
        a[i] = [x/v for x in a[i]]
        for k, row in enumerate(a):
            if k != i and row[j]:
                a[k] = [x-row[j]*y for x,y in zip(row,a[i])]
        piv.append(j)
    return a, piv


bits = list(product((0,1),repeat=7))
marks = [t for t in bits if sum(t)<=3]
parities = {x:{t:(-1)**sum(i*j for i,j in zip(x,t)) for t in marks} for x in bits}


def span(xs, d, transpose=False):
    rows = [[parities[x][t] for t in marks if sum(t)<=d] for x in xs]
    if not rows:
        return [], []
    if transpose:
        rows = list(zip(*rows))
    return reduce_rows(rows, len(rows[0]))


@lru_cache(None)
def sector(p,r,s,c,k):
    xs = [x for x in bits if (sum(x[:r])+2*sum(x[r:r+s]))%p==c]
    raw = len(xs)
    if k>1:
        # In a row-reduced basis for diagonal functions, an indicator is
        # available exactly when a row has just one nonzero entry.
        a, piv = span(xs,2,True)
        forced = {i for row,i in zip(a,piv) if sum(map(bool,row))==1}
        xs = [x for i,x in enumerate(xs) if i not in forced]
        # Discarding these coloops cannot produce a new one.
        if forced:
            a, piv = span(xs,2,True)
            assert all(sum(map(bool,row))>1 for row in a[:len(piv)])
    assert all(tuple(x[:r+s]+y) in xs for x in xs for y in product((0,1),repeat=7-r-s))
    affine = len(span(xs,1)[1])==8
    # Average actual diagonal Pauli observables over subsets, not over
    # any presumed symmetry of amplitudes. Keep unique moment columns.
    blocks = defaultdict(list)
    for t in marks:
        if not any(t[r+s:]):
            blocks[sum(t[:r]),sum(t[r:r+s])].append(t)
    dims = list(map(len,blocks.values()))
    degs = [sum(key) for key in blocks]
    cols = sorted({tuple(Q(sum(parities[x][t] for t in ts),len(ts))
                         for ts in blocks.values()) for x in xs})
    return raw,len(xs),affine,dims,degs,cols


def minimum(sects,b_tuple):
    # Solve KKT equations for the semidefinite quadratic form. Feasible
    # affine constraints imply existence of a minimizer even if singular.
    _,_,_,dims,degs,_ = next(iter(sects.values()))
    cols = [(c,col) for c,v in sects.items() for col in v[-1]]
    n = len(cols)
    eq = [[int(c==d) for d,col in cols] for c in sects]
    b = [1]*len(eq)
    ref = min(sects)
    for c in sects:
        if c!=ref:
            for i,w in enumerate(degs):
                if 1<=w<=2:
                    eq.append([col[i]*((d==c)-(d==ref)) for d,col in cols])
                    b.append(0)
    eqr,piv = reduce_rows([row+[rhs] for row,rhs in zip(eq,b)],n)
    if any(row[n] for row in eqr[len(piv):]):
        return None
    wt = [m*[0,5,1,3][w] for m,w in zip(dims,degs)]
    def inner(x,y):
        return sum(w*i*j for w,i,j in zip(wt,x,y))
    av = [[Q(b_tuple.count(c),3)*t for t in col] for c,col in cols]
    mat = [[inner(x,y) for y in av]+[row[i] for row in eq]+[0] for i,x in enumerate(av)]
    mat.extend(row+[0]*len(eq)+[rhs] for row,rhs in zip(eq,b))
    a,piv = reduce_rows(mat,len(mat))
    assert all(not row[-1] for row in a[len(piv):])
    sol = [Q(0)]*len(mat)
    for row,j in zip(a,piv):
        sol[j] = row[-1]
    assert all(sum(t*x for t,x in zip(row,sol))==row[-1] for row in mat)
    moment = [sum(t*x for t,x in zip(row,sol)) for row in zip(*av)]
    return inner(moment,moment)


def orbit(p,r,s,b):
    return min(''.join(map(str,sorted((sgn*c+shift+u)%p for c in b)))
               for sgn,shift in ((1,0),(-1,r)) for u in ([0,2] if s else [0]))


def check(p,r,s,b):
    if p==4 and r==4 and len({c%2 for c in b})==1:
        return 'square',None
    sects = {c:sector(p,r,s,c,b.count(c)) for c in sorted(set(b))}
    # Enumerate the shifts of each individual preserving or flipping error.
    coeff = [1]*r+[2]*s+[0]*(7-r-s)
    shifts = Counter([0]*8+[sign*a%p for a in coeff for sign in (1,-1)])
    for j in range(p):
        raw = sector(p,r,s,j,1)[0]
        if sum(shifts[(j-c)%p] for c in b)>raw:
            return 'count',None
    if any(v[1]<b.count(c)*shifts[0] for c,v in sects.items()):
        return 'size',None
    if any(not v[2] for v in sects.values()):
        return 'span',None
    m = minimum(sects,b)
    if m is None:
        return 'moments',None
    return ('minimum' if m>1 else 'survive'),m


if __name__=='__main__':
    expected = {(4,3,'011'):Q(1,15),(4,3,'012'):Q(0),
                (4,3,'013'):Q(1,12),(5,2,'012'):Q(1,5)}
    for p in (4,3):
        outcomes = defaultdict(set)
        total = 0
        for r in range(4,8):
            for s in range(8-r if p==4 else 1):
                for b_tuple in combinations_with_replacement(range(p),3):
                    if len(set(b_tuple))==1:
                        continue
                    key = (r,s,orbit(p,r,s,b_tuple))
                    outcomes[key].add(check(p,r,s,b_tuple))
                    total += 1
        assert all(len(v)==1 for v in outcomes.values())
        result = {key:next(iter(v)) for key,v in outcomes.items()}
        remaining = {k:v for k,(typ,v) in result.items() if typ=='survive'}
        print(p, total, len(result), Counter(typ for typ,v in result.values()))
        print('survivors',remaining)
        print('minimum failures',{k:v for k,(typ,v) in result.items() if typ=='minimum'})
        if p==4:
            assert remaining==expected
        else:
            assert set(remaining) == {(5,0,'002'),(6,0,'001'),(6,0,'011'),(6,0,'012'),
                                      (6,0,'112'),(7,0,'012'),(7,0,'022')}

"""Integer certificate for a common weight-seven Pauli.

The checks use the actual orbit sizes, unnormalized matrix entries
and explicit exterior powers. Only the standard library is needed.
"""
from collections import Counter
from functools import cache, lru_cache, reduce
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from math import factorial, gcd, prod
from operator import xor
from pathlib import Path


def check(ok, why):
    if not ok:
        raise ValueError(why)


def sign(p):
    return (-1)**sum(i>j for a,i in enumerate(p) for j in p[a+1:])


def axis(t):
    return min(t,255-t)


G = tuple(permutations(range(4)))
LETTERS = tuple(16*a+b for a in range(8) for b in range(16)
                if a.bit_count() == b.bit_count())
UNITS = {v:1 << (3*j) for j,v in enumerate(LETTERS)}
ONE = (1,2,4,8)
TWO = (3,5,6)


def permute(g,x):
    return sum(((x>>i)&1)<<j for j,i in enumerate(g))


def mapping(g,h,transpose=False):
    # Row in the high nibble, column in the low nibble.
    a = [permute(g,i) for i in range(16)]
    b = [permute(h,i) for i in range(16)]
    if transpose:
        return bytes(axis(a[j]*16+b[i]) for i,j in product(range(16),repeat=2))
    return bytes(axis(a[i]*16+b[j]) for i,j in product(range(16),repeat=2))


def variables():
    actions = [mapping(g,g,t) for g in G for t in (False,True)]
    index = {}
    reps = []
    weights = []
    for u in combinations_with_replacement(LETTERS,6):
        j = reduce(xor,u)
        if j < u[-1] or j not in UNITS:
            continue
        w = bytes(u+(j,))
        if w in index:
            continue
        orb = {bytes(sorted(w.translate(a))) for a in actions}
        check(w == min(orb) and not any(v in index for v in orb),'orbit order')
        for v in orb:
            index[v] = len(reps)
        reps.append(w)
        m = factorial(7)//prod(factorial(r) for r in Counter(w).values())
        weights.append(128*m*len(orb))
    check((len(reps),len(index)) == (9058,352090),'orbit count')
    return index,reps,weights


def primitive(t):
    row = sorted((i,w) for i,w in t.items() if w)
    if not row:
        return ()
    d = gcd(*(w for _,w in row))*(1 if row[0][1]>0 else -1)
    return tuple((i,w//d) for i,w in row)


def low(index):
    # Three slots left after tracing the high bit against a local test.
    keep,change = [],[]
    for a,b in product(range(4),range(8)):
        d = a.bit_count()-b.bit_count()
        if not d:
            keep.append(16*a+b)
        elif abs(d)==1:
            change.append((16*a+b,128 if d<0 else 8))
    swap = mapping(G[0],(0,1,3,2))
    for size in (0,2):
        n = 7-size
        masks = [0]
        if not size:
            masks += [1<<i for i in range(7)]
            masks += [(1<<i)|(1<<j) for i,j in combinations(range(7),2)]
        for u,v in product(combinations_with_replacement(keep,n),
                           combinations_with_replacement(change,size)):
            if reduce(xor,u+tuple(x for x,h in v)):
                continue
            tail = tuple(x+h for x,h in v)
            odd = sum(h==128 for x,h in v)%2
            terms = []
            for a in range(1<<n):
                if a.bit_count()%2 != odd:
                    continue
                word = [x+136*((a>>j)&1) for j,x in enumerate(u)]
                w = bytes(sorted(axis(x) for x in tuple(word)+tail))
                terms.append((a,index[w],index[bytes(sorted(w.translate(swap)))]))
            for s in masks:
                c = Counter()
                for a,i,j in terms:
                    t = (-1)**((a&s).bit_count())
                    c[i] -= t
                    c[j] += 3*t
                yield primitive(c)


def alternating(index,reps):
    group = [(mapping(G[0],g),sign(g)) for g in G]
    for w in reps:
        c = Counter()
        for u,t in group:
            c[index[bytes(sorted(w.translate(u)))]] += t
        yield primitive(c)


def equations(index,reps):
    a = set(low(index))-{()}
    b = set(alternating(index,reps))-{()}
    check((len(a),len(b),len(a|b)) == (7171,405,7576),'equation count')
    return sorted(a|b,key=lambda t:(len(t),t))


def logical(k,terms):
    check(k in (0,1,2),'transpose count')
    words = list(product(range(3),repeat=4))
    ids = {x:i for i,x in enumerate(words)}
    a = [[0]*81 for _ in words]
    for g,c in terms:
        check(tuple(g) in G and type(c) is int,'logical coefficient')
        for x in words:
            y = tuple(x[i] for i in g)
            u = ids[x[:k]+y[k:]]
            v = ids[y[:k]+x[k:]]
            a[u][v] += c
    check(a == list(map(list,zip(*a))),'logical symmetry')
    # Each logical test is a positive multiple of a projection.
    tr = sum(r[i] for i,r in enumerate(a))
    sq = sum(x*x for r in a for x in r)
    check(tr>0 and sq>0,'logical trace')
    for r in a:
        for j,s in enumerate(a):
            check(tr*sum(x*y for x,y in zip(r,s)) == sq*r[j],'logical square')
    return tr*tr//sq


@cache
def tables(shape):
    rows = [combinations_with_replacement(range(i,len(shape)),n)
            for i,n in enumerate(shape)]
    return tuple(t for t in product(*rows) if all(
        x<y for a,b in zip(t,t[1:]) for x,y in zip(a,b)))


@cache
def choices(t):
    m = sum(bool(row) for row in t)
    out = []
    for v in product(*(sorted(set(row)) for row in t[:m])):
        if len(set(v)) != m:
            continue
        tail = tuple(row[:row.index(x)]+row[row.index(x)+1:]
                     for x,row in zip(v,t))+t[m:]
        out.append((v,tail))
    return out


def charge(w,axes):
    return reduce(xor,(axes[x] for row in w for x in row),0)


def selected(shape,k):
    target = (1<<k)-1
    for a,b,c in product(*(tables(x) for x in shape)):
        d = charge(a,ONE)^charge(b,TWO)^charge(c,TWO)
        if d in (target,15-target):
            yield a,b,c


def letter(k,a,b):
    # Partial transpose then X conjugation on the first k slots.
    m = (1<<k)-1
    x = (a^b^m)&m
    return UNITS[axis(16*(a^x)+(b^x))]


def times(a,b):
    if not a or not b:
        return {}
    if len(a)>len(b):
        a,b = b,a
    if len(a)==1 and 0 in a and a[0]==1:
        return b
    t = {}
    for x,v in a.items():
        for y,w in b.items():
            j = x+y
            t[j] = t.get(j,0)+v*w
    return {j:v for j,v in t.items() if v}


@cache
def minor(k,kind,a,b):
    axes = ONE if kind==0 else TWO
    result = Counter()
    for g in permutations(range(len(a))):
        h = {0:sign(g)}
        for i,j in enumerate(g):
            x,y = axes[a[i]],axes[b[j]]
            row = {letter(k,x,y):1}
            if kind:
                row[letter(k,x,15-y)] = kind
            h = times(h,row)
        result.update(h)
    return {x:y for x,y in result.items() if y}


@lru_cache(maxsize=30000)
def entry(k,kind,t,u):
    if not t[0]:
        return {0:1}
    h = Counter()
    for a,v in choices(t):
        for b,w in choices(u):
            p = times(minor(k,kind,a,b),entry(k,kind,v,w))
            h.update(p)
    return {x:y for x,y in h.items() if y}


def accumulate(k,shape,directions,out):
    check(len(shape)==3 and tuple(map(len,shape))==(4,3,3),'row lengths')
    n = sum(map(sum,shape))
    check(n<=7 and all(type(x) is int and x>=0
                       for t in shape for x in t) and
          all(all(x>=y for x,y in zip(t,t[1:])) for t in shape),'partitions')
    basis = list(selected(shape,k))
    check(basis and directions and all(len(z)==len(basis)
          and all(type(x) is int for x in z) for z in directions),'probe coordinates')
    cols = list(zip(*directions))
    offset = (7-n)*letter(k,0,0)
    # Every test matrix is symmetric, so use only half the entries.
    for i,t in enumerate(basis):
        for j in range(i+1):
            v = sum(x*y for x,y in zip(cols[i],cols[j]))*(1 if i==j else 2)
            if not v:
                continue
            polys = [entry(k,h,a,b) for h,a,b in zip((0,1,-1),t,basis[j])]
            polys.sort(key=len)
            terms = times(times(*polys[:2]),polys[2])
            for key,w in terms.items():
                z = offset+key
                out[z] = out.get(z,0)+v*w


def checks(data):
    forms = data['forms']
    ranks = [logical(k,g) for k,g in forms]
    print('Logical ranks',ranks,flush=True)
    index,reps,weights = variables()
    rows = equations(index,reps)
    z = data['coeff']
    check(len(rows)==len(z) and all(type(x) is int for x in z),'equation weights')
    coeff = [0]*len(reps)
    for row,w in zip(rows,z):
        for j,c in row:
            coeff[j] += w*c
    print(len(reps),'variables,',len(rows),'equations',flush=True)
    tests = data['tests']
    check(all(type(t) is int and t in range(len(forms)) for t,s,V in tests),
          'form index')
    for i,(k,g) in enumerate(forms):
        terms = {}
        blocks = count = 0
        for t,p,v in tests:
            if i != t:
                continue
            accumulate(k,tuple(map(tuple,p)),v,terms)
            blocks += 1
            count += len(v)
        entry.cache_clear()
        # Look up only the valid parity words. All other entries vanish.
        maps = [(mapping(G[0],h),w) for h,w in g]
        for key in list(terms):
            if terms[key]==0:
                del terms[key]
        for w in index:
            key = sum(UNITS[a] for a in w)
            a = terms.get(key,0)
            if a:
                for m,c in maps:
                    coeff[index[bytes(sorted(w.translate(m)))]] += c*a
        print('Form',i,'blocks',blocks,'vectors',count,
              'monomials',len(terms),flush=True)
    t = data['negative']
    check(type(t) is int and t>0,'target sign')
    den = 128*factorial(7)*48
    residual = 0
    for a,w,m in zip(coeff,reps,weights):
        check(den%m==0,'orbit denominator')
        if all(v%17==0 for v in w):
            a += t*m
        residual += a*a*(den//m)
    print('Target',t,'weighted squared remainder',residual,'denominator',den,
          flush=True)
    check(residual < 81*den*t*t,'full parity sign')
    return residual


if __name__ == '__main__':
    checks(json.loads(Path(__file__).with_name('ax4proof.json').read_text()))

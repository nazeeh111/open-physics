"""Three copies with a rank-one or rank-six projector orthogonal to the code.

All coefficients use integral arithmetic. We obtain the one-site matrices
from permutations and trace maps, then evaluate the alternating test
vectors using a two by two determinant.
"""
from functools import cache
from itertools import product, combinations_with_replacement as repeats
from math import comb
from fractions import Fraction
from pathlib import Path
import json
from linear import require, combine, put, Basis, certificate


def matrix(f):
    return [[f(i,j) for j in range(8)] for i in range(8)]


def perm(a,b,c):
    def move(j):
        x = (j//4, j//2 % 2, j % 2)
        return 4*x[a] + 2*x[b] + x[c]
    return matrix(lambda i,j: int(i == move(j)))


def add(*pairs):
    return matrix(lambda i,j: sum(q*T[i][j] for q,T in pairs))


def multiply(U,V):
    return matrix(lambda i,j: sum(U[i][k]*V[k][j] for k in range(8)))


def spin(T):
    return matrix(lambda i,j: int(i//4 == j//4) *
                  (T[i%4][j%4]+T[i%4+4][j%4+4]) - T[i][j])


def dot(U,V):
    return sum(a*b for x,y in zip(U,V) for a,b in zip(x,y))


identity = perm(0,1,2)
swap = perm(1,0,2)
far = perm(2,1,0)
near = perm(0,2,1)
A,B,C = (add((2,T),(-1,identity)) for T in (swap,far,near))
letters = [identity, A, B, C, add((1,C),(-1,multiply(A,B)))]
sizes = (1,3,3,3,6)
for i,j in product(range(5),repeat=2):
    require(dot(letters[i],letters[j]) == 8*sizes[i]*int(i==j),
            "wrong local matrix norm")


def swap_rows():
    # Expand 2 L_h S_01 in the L_t basis.
    F = [[0]*5 for t in letters]
    for h,L in enumerate(letters):
        M = multiply(L,swap)
        for t,R in enumerate(letters):
            v,rem = divmod(2*dot(M,R),dot(R,R))
            require(not rem, "fractional swap")
            F[t][h] = v
        require(add(*[(F[t][h],R) for t,R in enumerate(letters)])==add((2,M)),
                "swap mismatch")
    return F


F = swap_rows()
wordset = list(repeats(range(5),7))
digit = tuple(product((0,1),repeat=3))


@cache
def index(c,w):
    t = w.count(4)
    if t % 2:
        return None
    slots = []
    for i in range(3):
        absent = w.count(3-i)
        weight = 7-w.count(0)-absent
        slots.append((c[i] if weight else 0, absent))
    return t,tuple(sorted(slots))


def low(k):
    t,slots = k
    active = t + sum(n for _,n in slots)
    return any(h == 0 and active-n in (1,2) for h,n in slots)


def collect(c,polynomial):
    row = {}
    for w,n in polynomial.items():
        k = index(c,w)
        if k is not None:
            put(row,{k:n})
    return row


one = {index((0,0,0),(0,)*7):1}


def times(f,g):
    out = {}
    for u,i in f.items():
        for v,j in g.items():
            w = tuple(sorted(u+v))
            out[w] = out.get(w,0)+i*j
    return {k:m for k,m in out.items() if m}


@cache
def swap_image(w):
    if not w:
        return {():1}
    return times(swap_image(w[:-1]), {(j,):a for j,a in enumerate(F[w[-1]]) if a})


def equalities(pure,rank):
    for w in wordset:
        # Multiplication by the swap affects copies 0 and 1.
        weight = 7-w.count(0)-w.count(3)
        f = swap_image(w)
        if weight == 0:
            flipped = {v:q*(-1)**(7-v.count(0)-v.count(2)) for v,q in f.items()}
        for c in digit:
            x,y,_ = c
            if x == y and (weight == 0 or (x == 0 and weight <= 2) or (x == 1 and rank == 1)):
                yield combine((3 if x == 0 else rank,collect(c,f)),(-128,collect(c,{w:1})))
            elif x != y and weight == 0:
                yield collect(c,f)
            if x == y and weight == 0 and (pure if x == 0 else rank == 1):
                yield collect(c,flipped)


@cache
def space(pure,rank):
    require(rank > 0, "empty test space")
    E = Basis()
    if pure:
        keys = {index(c,w) for c in digit for w in wordset}
        for k in keys:
            if k is not None and low(k):
                E.insert({k:1})
    for row in equalities(pure,rank):
        E.insert(row)
    return E


def scalar(name,i,j,w,rank=1):
    require(i in (0,1) and j in (0,1) and w in range(8), "unknown scalar")
    require(name in ('A','B','S','D') and (name!='D' or i==j), "unknown test")
    out = {}
    for h in range(8):
        # For each marked input compute the coefficient of z^w by multiplication.
        a = [1]
        for k in range(7):
            t = -1 if k<h else 3
            a = [p+t*q for p,q in zip(a+[0],[0]+a)]
        d = int(h==w)
        n = {'A':d, 'B':a[w], 'S':(-1)**h*a[w],
             'D':(3 if i==0 else rank)*a[w]-128*d}[name]
        word = (0,)*(7-h)+(1,)*h
        put(out,collect((i,j,0),{word:n*comb(7,h)*3**h}))
    return out

# Two vectors in the one-excitation subspace, then the all-zero vector.
probes = ({1:1,2:-1},{1:1,2:1,4:-2},{0:1})
right = {'id':identity,'swap':swap,'far':far,
         'cycle':perm(1,2,0),'inverse':perm(2,0,1)}


@cache
def local(permname,flip):
    mats = [multiply(T,right[permname]) for T in letters]
    if flip:
        mats = list(map(spin,mats))
    def value(a,b):
        d = {}
        for tag,V in enumerate(mats):
            n = sum(p*q*V[i][j] for i,p in probes[a].items() for j,q in probes[b].items())
            if n:
                d[tag,] = n
        return d
    return [[value(i,j) for j in range(3)] for i in range(3)]


@cache
def powers(name,flip,n):
    # Coefficients of (z^T L w)^n in the numbers of second-basis-vector slots.
    if not n:
        return {(0,0):{():1}}
    tab = {}
    T = local(name,flip)
    for (a,b),m in powers(name,flip,n-1).items():
        for i,j in product(range(2),repeat=2):
            put(tab.setdefault((a+i,b+j),{}),times(m,T[i][j]))
    return tab


@cache
def polynomial(name,flip,r,k):
    T = local(name,flip)
    det = combine((1,times(T[0][0],T[1][1])),(-1,times(T[0][1],T[1][0])))
    f = {():1}
    for _ in range(k):
        f = times(f,det)
    for _ in range(7-r):
        f = times(f,T[2][2])
    return {ij:times(x,f) for ij,x in powers(name,flip,r-2*k).items()}


@cache
def entry(c,r,k,i,j,name,flip):
    return collect(c,polynomial(name,flip,r,k)[i,j])


def matrix_test(key,z,rank):
    tag,code,r,k = key
    require(all(type(t) is int for t in z) and any(z), "invalid test direction")
    if tag == 'A':
        require(code=='' and r in range(8) and k==0 and len(z)==2, "weight block")
        return combine(*[(z[i]*z[j],scalar('A',i,j,r)) for i,j in product(range(2),repeat=2)])
    require(0<=2*k<=r<=7, "test positions")
    u = r-2*k+1
    require(len(z) == u*(2 if tag=='c' else 1), "test dimension")
    if tag == 'c':
        require(code in ('0','1'), "stacked test")
    else:
        c = tuple(map(int,code))
        require(c in digit and (tag in ('m','q') or
                (tag in ('s','b') and c[:2]==(0,0)) or
                (tag=='d' and c[:2]==(1,1)) or
                (tag=='u' and c==(1,1,1)) or
                (tag=='t' and c==(0,0,0))), "test type")
    terms = {'m':[(1,'id')],'q':[(1,'id')],'s':[(1,'swap')],
             'b':[(3,'id'),(-1,'swap')],'c':[(1,'swap')],
             'd':[(rank,'id'),(-1,'swap')],
             'u':[(rank*rank-1,'id'),(-rank,'swap'),(-rank,'far'),(1,'cycle'),(1,'inverse')],
             't':[(8,'id'),(-3,'swap'),(-3,'far'),(1,'cycle'),(1,'inverse')]}
    out = {}
    for a,v in enumerate(z):
        for b,w in enumerate(z):
            if not v*w:
                continue
            if tag == 'c':
                c = (b//u,a//u,int(code))
            for scale,op in terms[tag]:
                put(out,entry(c,r,k,a%u,b%u,op,tag!='m'),scale*v*w)
    return out


def test_row(spec,rank):
    if len(spec)==2:
        return matrix_test(*spec,rank)
    require(spec[0]!='A' or spec[1]==spec[2], "mixed means have no prescribed sign")
    return scalar(*spec,rank)


cases = {
    # filename, purity, rank of X, penalty for A1+A2, strict lower bound
    'six':  (False, 6, 0, Fraction(1,12)),
    'one':  (False, 1, 1, Fraction(68,10000)),
    'ten':  (False, 1, 10, Fraction(678,10000)),
    'pure': (True,  1, 0, Fraction(4396,10000)),
}


def target_form(penalty):
    return combine((3,scalar('B',0,1,1)), (3,scalar('B',0,1,2)),
                   (128*penalty,scalar('A',0,0,1)), (128*penalty,scalar('A',0,0,2)))


def verify(name,obj,recover=False):
    pure,rank,penalty,threshold = cases[name]
    d = obj['scale']
    c = obj['constant']
    require(type(d) is int and type(c) is int and d>0 and c>0, "positive scale")
    bound = Fraction(c,128*d)
    require(bound>threshold,"insufficient lower bound")
    target = target_form(penalty)
    difference = combine((d,target),(-c,one))
    rows = []
    for multiplier,spec in obj['tests']:
        require(type(multiplier) is int and multiplier>0, "nonpositive weight")
        row = test_row(spec,rank)
        rows.append(row)
        put(difference,row,-multiplier)
    eq = space(pure,rank)
    require(not eq.reduce(difference)[0], "nonzero residual")
    if recover:
        # Optional slower cross-check, deriving all weights from the directions.
        q,z = certificate(eq,one,rows,target)
        require(q==128*bound, "recovered constant")
        for i,(n,_) in enumerate(obj['tests'],1):
            require(n*z[0]==-z[i]*d, "recovered coefficient")
    print(name,'>',threshold,'tests',len(rows),'equation rank',len(eq.pivots),flush=True)
    return bound


def check_all(recover=False):
    for name in cases:
        obj = json.loads(Path(__file__).with_name(name+'.json').read_bytes())
        verify(name,obj,recover)


if __name__ == '__main__':
    import sys
    check_all('--recover' in sys.argv)

"""Verify exclusion of a fixed parity on four sites by integer arithmetic."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement as words, permutations, product
import json
from math import factorial, prod
from pathlib import Path

from three import check, times, phi, pair_word, ops


def category(x,y,axis):
    return tuple(0 if not p else 2 if axis and p==3 else 1 for p in (x,y,x^y))


letters=[sorted({category(x,y,k) for x,y in product(range(4),repeat=2)})
         for k in (0,1)]
representatives=[{category(x,y,k):(x,y) for x,y in product(range(4),repeat=2)}
                 for k in (0,1)]
digits=[{w:j for j,w in enumerate(h)} for h in letters]


def parse(word):
    a=tuple(int(x) for x in word)
    check(len(a)==7 and max(a[4:])<5,'invalid word')
    return a[:4],a[4:]


@lru_cache(maxsize=None)
def reduce_word(left,right):
    a=[letters[1][i] for i in left]
    b=[letters[0][i] for i in right]
    if sum(all(t) for t in a+b)%2:
        return None
    if any(sum(t[i]==1 for t in a)%2 for i in range(3)):
        return None
    def shifted(t,i):
        return tuple(2-x if j!=i and x!=1 else x for j,x in enumerate(t))
    def perm(x,g):
        return tuple(sorted(tuple(t[j] for j in g) for t in x))
    return min((perm([shifted(t,i) for t in a] if i!=3 else a,g),perm(b,g))
               for g in permutations(range(3)) for i in range(4))


@lru_cache(maxsize=None)
def fourier(seq,k):
    d={():1}
    for i in seq:
        x,y=representatives[k][letters[k][i]]
        t=Counter()
        for p in range(4):
            j=digits[k][category(p,p^x^y,k)]
            t[(j,)]+=(-1)**phi(p,x)
        d=times(d,t)
    return d


def add_eq(out,word,c):
    a,b=parse(word)
    check(sum(letters[1][i][0]>0 for i in a)+sum(letters[0][i][0]>0 for i in b)<=2,
          'equation support')
    out[reduce_word(a,b)]-=128*c
    for u,x in fourier(a,1).items():
        for v,y in fourier(b,0).items():
            out[reduce_word(u,v)]+=3*c*x*y


def linear(terms):
    f=Counter()
    for a,t in terms:
        for w,b in t.items():
            f[w]+=a*b
    return {w:v for w,v in f.items() if v}


@lru_cache(maxsize=None)
def site(k,perm,flip):
    # Build local matrices in the ordinary computational basis, with
    # multiplication by the specified replica permutation on the right.
    A=[[Counter() for _ in range(8)] for _ in range(8)]
    for x in range(8):
        y=sum(((x>>(2-p))&1)<<(2-i) for i,p in enumerate(perm))
        for p,q in product(range(4),repeat=2):
            z,c=pair_word(p,q,y)
            u,v=z,x
            if flip:
                u=(z&3)|((x&4)^4)
                v=(x&3)|((z&4)^4)
                if (z^x)&4:
                    c=-c
            A[u][v][(digits[k][category(p,q,k)],)]+=c
    V=({1:1},{2:1},{4:1}) if k else ({1:1,2:-1},{1:1,2:1,4:-2})
    def elem(f,g):
        return linear((x*y,A[i][j]) for i,x in f.items() for j,y in g.items())
    return A[0][0],[[elem(f,g) for g in V] for f in V]


def sign(p):
    return (-1)**sum(x>y for j,y in enumerate(p) for x in p[:j])


def determinant(X):
    def term(p):
        u={():1}
        for i,j in enumerate(p):
            u=times(u,X[i][j])
        return u
    return linear((sign(p),term(p)) for p in permutations(range(len(X))))


def adjugate(M):
    def co(i,j):
        return determinant([[M[(i+r)%3][(j+s)%3] for s in (1,2)] for r in (1,2)])
    return [[co(i,j) for j in range(3)] for i in range(3)]


def symmetric(M,n):
    # Sum over every pair of row and column words, with given contents.
    d=len(M)
    A={((),()):{():1}}
    for _ in range(n):
        B=defaultdict(Counter)
        for (a,b),f in A.items():
            for i,j in product(range(d),repeat=2):
                g=times(f,M[i][j])
                if g:
                    B[tuple(sorted(a+(i,))),tuple(sorted(b+(j,)))].update(g)
        A=B
    return A


@lru_cache(maxsize=None)
def group(k,perm,flip,l,n=None):
    h=3 if k else 2
    if n is None:
        n=4 if k else 3
    check(len(l)==h and list(l)==sorted(l,reverse=True)
          and l[-1]>=0 and sum(l)<=n,'invalid shape')
    H,M=site(k,perm,flip)
    u=l[0]-l[1]
    v=l[1]-l[2] if k else 0
    w=l[-1]
    A=symmetric(M,u)
    B=symmetric(adjugate(M),v) if v else {((),()):{():1}}
    F={():factorial(h)**w*2**v}
    for _ in range(n-sum(l)):
        F=times(F,H)
    for _ in range(w):
        F=times(F,determinant(M))
    basis=list(product(words(range(h),u),words(range(h),v)))
    G={}
    for i,(a,b) in enumerate(basis):
        for j,(c,d) in enumerate(basis):
            if (a,c) in A and (b,d) in B:
                G[i,j]=times(F,times(A[a,c],B[b,d]))
    return len(basis),G


def add_test(out,label,z,value):
    check(value>0 and all(type(i) is int for i in z),'positive form')
    key=label[0]
    if key=='sq':
        a,b=parse(label[1])
        check(z==[1] and any(all(not letters[1][i][j] for i in a) and
              all(not letters[0][i][j] for i in b) for j in range(3)),'square')
        out[reduce_word(a,b)]+=value
        return
    check(key in ops and len(label)==6,'bad parameters')
    for coeff,p in ops[key]:
        m,A=group(1,p,key!='a',tuple(label[1:4]))
        d,B=group(0,p,key!='a',tuple(label[4:]))
        check(len(z)==m*d,'test dimension')
        for (h,t),q in B.items():
            f=linear((z[i*d+h]*z[j*d+t],r) for (i,j),r in A.items()
                     if z[i*d+h] and z[j*d+t])
            for a,x in f.items():
                for b,y in q.items():
                    out[reduce_word(a,b)]+=value*coeff*x*y


def verify(path):
    d=json.loads(Path(path).read_text())
    out=Counter()
    for w,c in d['eq']:
        add_eq(out,w,int(c))
    for lab,z,c in d['tests']:
        add_test(out,lab,z,int(c))
    out.pop(None,None)
    u=out.pop(reduce_word((0,)*4,(0,)*3),0)
    r=sum(abs(v) for v in out.values())
    print('Four-site parity exclusion.',len(d['tests']),'positive tests and',
          len(d['eq']),'equalities, constant',u,'remainder at most',r)
    check(u+r<0,'not strictly negative')


if __name__=='__main__':
    verify(Path(__file__).with_name('parity.json'))

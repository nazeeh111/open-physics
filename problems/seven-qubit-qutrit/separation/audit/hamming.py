"""Independent finite checks for the full Hamming support.

Use the syndrome kernel rather than evaluating the generator,
and compare the coefficients of each oriented cross equation as
formal ratios. No complex arithmetic or tolerance is needed.
"""
from itertools import combinations, product
from functools import reduce
from operator import xor

N = 127
BITS = tuple(1<<i for i in range(7))
CUBE = range(128)
E = tuple((f,g) for f,g in product(CUBE,repeat=2) if (f|g).bit_count()<=2)


def check(condition, what):
    if not condition:
        raise ArithmeticError(what)


def syndrome(x):
    return reduce(xor, [j for j,u in enumerate(BITS,1) if u&x],0)


H = tuple(x for x in CUBE if syndrome(x)==0)


def sign(g,x):
    return (-1)**((g&x).bit_count())


def character(g):
    return tuple(sign(g,x) for x in H)


def controls():
    check(len(H)==16 and len(E)==211,'sizes')
    check(all((x^y).bit_count()>=3 for x,y in combinations(H,2)),'distance')
    check(len({x^i for i in (0,)+BITS for x in H})==128,'perfect packing')
    # tau is also total parity on H.
    A,B = [{x for x in H if sign(N,x)==s} for s in (1,-1)]
    for f,g in E:
        G = tuple(sum(sign(g,x) for x in L if (x^f) in R)
                  for L,R in product((A,B), repeat=2))
        check(G==((8,0,0,8) if not f|g else (0,0,0,0)),('Steane',f,g,G))
    chars = [character(a^i) for a in (0,N) for i in (0,)+BITS]
    check(len(set(chars))==16,'character count')
    for i,j in combinations(chars,2):
        check(sum(x*y for x,y in zip(i,j))==0,'orthogonality')
    for i in (0,)+BITS:
        seen = {character(g) for f,g in E if f==i}
        check(seen<=set(chars) and set(chars)-seen=={character(N),character(N^i)},
              'characters left after cross tests')
    return len(E)


def split_rows():
    # A symbolic term (b,n,d) represents f_{i,b} times the conjugated
    # amplitude at n divided by the one at d. Read n directly from the
    # output of the matrix unit, without using the split formula.
    seen = set()
    for j,k in combinations(BITS,2):
        m = j|k
        i = 1 << (syndrome(m)-1)
        for inp in (0,j,k,m):
            pairs = [(s^i,s^m) for s in CUBE if s&m==inp and s^m in H]
            check(len(pairs)==4 and all(d in H for d,n in pairs),'shifted support')
            A = {d for d,n in pairs if not d&i}
            B = {d^N for d,n in pairs if d&i}
            check(len(A)==len(B)==2 and not A&B,'split sizes')
            t = sign(N,min(A))
            K = {s for s in H if not s&i and sign(N,s)==t}
            check(A|B==K,'slice')
            # Compare ordered Laurent monomials including the relative sign.
            row = {(int(bool(d&i)),n,d):sign(N,d)*t for d,n in pairs}
            a,b = sorted(A)
            c,d = sorted(B)
            expected = {(0,a^N,b):1, (0,b^N,a):1,
                        (1,c,d^N):-1, (1,d,c^N):-1}
            check(row==expected,'oriented identities')
            seen.add((i,t,tuple(sorted(A))))
    check(len(seen)==84,'all ordered splits')
    for i,t in product(BITS,(1,-1)):
        K = [s for s in H if not s&i and sign(N,s)==t]
        check(len(K)==4 and all((i,t,A) in seen for A in combinations(K,2)),
              'six choices on each slice')
        check(sum(sign(N,s) for s in K)==4*t,'tau coefficient')
        for j in BITS:
            check(sum(sign(j,s) for s in K)==4*int(i==j),'sign coefficient')
    for s,i,j in product(H,BITS,BITS):
        check(sign(j,s^i)==sign(j,s)*(1-2*int(i==j)),'flipped bias')
    return len(seen)


if __name__=='__main__':
    print('Steane compressions including the identity',controls())
    print('Oriented full-support equations',split_rows())

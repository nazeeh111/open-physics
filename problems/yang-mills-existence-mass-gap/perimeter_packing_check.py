"""Exact corner actions, quotient fiber and dyadic scale checks."""
from itertools import product
from math import comb


def mul(x,y):
    a,i=x
    b,j=y
    return (a+b,(i+j)%5)


def inv(x):
    return (-x[0],(-x[1])%5)


def fold(g):
    return (g[0]%3,g[1]%5)


def product_word(row):
    acc=(0,0)
    for g in row:
        acc=mul(acc,g)
    return fold(acc)


def corners():
    G=list(product(range(3),range(5)))
    tested=wrong=0
    for i in range(3):
        for j in range(5):
            row=[G[(11*i+7*j+3*z)%len(G)] for z in range(4)]
            for z in [(0,j) for j in range(5)]:
                a,b,c,d=row
                zz=[fold(mul(a,z)),b,fold(mul(inv(z),c)),d]
                assert product_word(row)==product_word(zz)
                assert product_word([a,c])==product_word([zz[0],zz[2]])
                wrong+=product_word([a,inv(c)])!=product_word([zz[0],inv(zz[2])])
                tested+=1
    return tested,wrong


def counts():
    n=0
    for m in range(1,14):
        for B in range(1,10):
            assert sum(comb(j-1,m-1) for j in range(m,m*B+1))==comb(m*B,m)
            assert comb(m*B,m)<=2**(m*B)
            n+=1
    return n


def levels():
    n=wrong=0
    for M in range(1,11):
        for bits in product((0,1),repeat=M):
            # The selected last level is the entire space, with
            # earlier sets arbitrary and potentially nonnested.
            rows=bits[:-1]+(1,)
            first=rows.index(1)+1
            assert first==1+sum(int(first>j) for j in range(1,M+1))
            for j,b in enumerate(rows,1):
                assert int(first>j)<=1-b
                wrong+=int(first>j)!=1-b
                n+=1
    return n,wrong


if __name__=="__main__":
    print("central shifts and sign failures:",*corners())
    print("composition cardinalities:",counts())
    print("nonnested tails and reverse-implication failures:",*levels())

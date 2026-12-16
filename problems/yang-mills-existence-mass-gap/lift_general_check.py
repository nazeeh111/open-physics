"""Product-tail and compactness counts for the general lifting argument."""
from fractions import Fraction
from itertools import product,permutations
from math import prod


def check():
    tests=wrong=0
    for k in (2,3,4):
        for n in range(k,6):
            for v in product(range(3),repeat=n):
                ordered=sorted(v,reverse=True)
                total=sum(prod(u) for u in permutations(v,k))
                assert sum(ordered[k-1:])**k<=total
                wrong+=sum(ordered[k-2:])**k>total
                tests+=1
    mesh=0
    for N in (1,2,4,8):
        H=sum(Fraction(1,j) for j in range(1,N+2))
        for r in range(1,5):
            val=0
            for ns in product(range(N+1),repeat=r):
                if sum(ns)>N:
                    continue
                tails=[sum(ns[i:]) for i in range(r)]
                val+=prod(Fraction(1,1+j) for j in tails)
                mesh+=1
            assert val<=H**r
    net=0
    for dim in range(2,8):
        for exponent in range(dim+1,dim+6):
            p=[Fraction(m**dim,m**exponent) for m in (1,2,4,8,16,32)]
            assert all(t>s for t,s in zip(p,p[1:]))
            net+=1
    print(f'{tests} ordered-tail bounds, {wrong} insufficient-removal controls')
    print(f'{mesh} nested mesh products, {net} rank net exponents')


if __name__=='__main__':
    check()

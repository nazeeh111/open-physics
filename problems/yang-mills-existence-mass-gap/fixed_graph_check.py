"""Exact tests for the separated word and graph-moment argument."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial, prod


def interaction(x,y):
    return Q(1, abs(x-y)**3) if x!=y else Q(0)


def graphs():
    cases = 0
    for sites in [(0,1,2,3),(-6,-1,4,11),(0,1,4,11,13)]:
        rows = [[interaction(x,y) for y in sites] for x in sites]
        budget2 = len(sites)*max(sum(v*v for v in row) for row in rows)
        for p in (2,4):
            stock = sum(prod(max(interaction(x,y) for y in xs if y!=x)
                             for x in xs) for xs in permutations(sites,p))
            assert stock <= (p-1)**p*budget2**(p//2)
            # Every directed component has one cycle plus incoming trees.
            # No restriction that the labels of different vertices differ.
            for edges in product(*[[j for j in range(p) if j!=i] for i in range(p)]):
                cost = sum(prod(rows[xs[i]][xs[edges[i]]] for i in range(p))
                           for xs in product(range(len(sites)),repeat=p))
                assert cost <= budget2**(p//2)
                cases += 1
    return cases


def newton():
    count = negative = 0
    for xs in combinations_with_replacement((-2,-1,0,1,3), 6):
        pows = [sum(x**j for x in xs) for j in range(7)]
        R = [1]
        for k in range(1,7):
            R.append(sum((-1)**(l-1)*factorial(k-1)//factorial(k-l)
                         * pows[l]*R[k-l] for l in range(1,k+1)))
            actual = factorial(k)*sum(prod(rows) for rows in
                                     combinations(xs,k))
            assert actual == R[-1]
            if k%2==0:
                assert pows[1]**k <= 2*R[k]+10**(k+2)*pows[2]**(k//2)
                count += 1
                negative += R[k] < 0
    assert negative>0
    return count, negative


def border():
    # For a kernel of power 2, the lower bound on the squared row norm
    # in dimension four diverges already on integer sup-norm shells.
    previous = Q(0)
    for m in (2,4,8,16,32,64):
        count = lambda j: (2*j+1)**4-(2*j-1)**4
        lower = sum(Q(count(j),(2*j)**4) for j in range(1,m+1))
        upper = sum(Q(count(j),j**6) for j in range(1,m+1))
        assert lower>previous+1 and upper<100
        previous = lower
    # Independent signs have vanishing off-diagonal correlations and
    # fourth moments of order n² from repeated points alone.
    for n in range(1,13):
        m4 = Q(sum(sum(x)**4 for x in product((-1,1),repeat=n)),2**n)
        assert m4 == 3*n*n-2*n


if __name__=="__main__":
    print(graphs(), "functional graph sums")
    print(newton(), "even moments and negative signed distinct sums")
    border()
    print("six critical row cases and twelve exact independent-sign moments")

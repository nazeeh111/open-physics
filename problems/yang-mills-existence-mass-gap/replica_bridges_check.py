"""Exact checks for three-replica kinetic interpolation and causal averages."""
from fractions import Fraction as Q
from itertools import product


def add(x,y):
    return tuple(a+b for a,b in zip(x,y))


def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def cross(x,y):
    return tuple(x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3))


def rotation(t,x):
    # Cayley angle 2 atan(sqrt(3)t) around (1,1,1), ending
    # at a signed cyclic permutation when t=1 or t=-1.
    skew = cross((1,1,1),x)
    return tuple(((1-3*t*t)*v+2*t*t*sum(x)+2*t*w)/(1+3*t*t) for v,w in zip(x,skew))


def sweep():
    n = wrong = constant = 0
    for width in (2,3,5,8,11):
        for a in product((-2,1,4),repeat=3):
            twitches = []
            for sign in (-1,1):
                old = a
                cost = Q(0)
                for j in range(width):
                    t = Q(sign*(j+1),width)
                    nxt = rotation(t,a)
                    assert dot(nxt,nxt) == dot(a,a)
                    assert rotation(-t,nxt) == a
                    cost += dot(sub(nxt,old),sub(nxt,old))
                    b = (j,2*j,-j-2)
                    v = (1,3*j,5)
                    actual = add(sub(rotation(t,b),old),rotation(t,v))
                    expected = add(rotation(t,add(sub(b,a),v)),sub(nxt,old))
                    assert actual == expected
                    wrong += add(sub(rotation(t,b),old),rotation(t-Q(sign,width),v)) != actual
                    old = nxt
                    n += 1
                assert old in (a[1:]+a[:1], a[-1:]+a[:-1])
                assert cost*width >= dot(sub(old,a),sub(old,a))
                twitches.append(cost)
                constant += 1
            assert twitches[0] == twitches[1]
    return n,wrong,constant


def signed():
    # A unit temporal step from Cayley t has even part O(t^2).
    checked = missed = 0
    for n in range(2,51):
        t=Q(1,n)
        for a in ((1,-1,0),(3,1,-4),(4,0,5)):
            ell = cross((1,1,1),a)
            def increment(s):
                z = sub(a,rotation(s,a))
                return dot(add(ell,z),add(ell,z))-dot(ell,ell)
            mean = (increment(t)+increment(-t))/2
            assert mean <= 12*t*t*dot(a,a)
            missed += increment(-t)>12*t*t*dot(a,a)
            checked += 1
    return checked,missed


def causal():
    count = 0
    for s in (1,2,4,8,16):
        X = {i:i**3+2*i+3 for i in range(80)}
        def value(j):
            return X[max(0,j)]
        def mean(j):
            return sum(Q(value(j-l)-X[0],s) for l in range(1,s+1))
        for j in range(79):
            before = mean(j)
            assert mean(j+1)-mean(j) == Q(value(j)-value(j-s),s)
            X[j] += j+1
            assert mean(j) == before
            X[j] -= j+1
            count += 1
    return count


def cross_ratio():
    count = 0
    P = ((10,2,4),(2,11,3),(4,3,9))
    for x,y in product(range(3),repeat=2):
        left=right=0
        for a,b in product(range(3),repeat=2):
            left += P[x][y]*P[a][b]
            right += P[x][b]*P[a][y]
            shifted = (P[x][b]*P[a][b]*P[a][y], P[x][b]*P[a][y]*P[a][b])
            assert shifted[0] == shifted[1]
            count += 1
        # The positive vector (1,1,1) is an unnormalized ground eigenvector.
        assert left==3*16*P[x][y] and right==16**2
    return count


if __name__ == "__main__":
    print("cyclic rotations, wrong time shifts, endpoint controls:", *sweep())
    print("averages, failures for one sign:", *signed())
    print("causal sliding sums:", causal())
    print("cross-products and ground normalization:", cross_ratio())

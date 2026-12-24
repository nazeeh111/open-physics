"""An exact obstruction to disposing of one mixed question in isolation."""
from fractions import Fraction as Q
from itertools import product


def check():
    lo, hi = Q(519704249929, 10**11), Q(519704249930, 10**11)

    def f(s):
        return s**3 - 2*s*s - 17*s + 2

    assert 5 < lo < hi < 6 and f(lo) < 0 < f(hi)
    x, r, theta = Q(10311961, 50000000), Q(57884993, 100000000), Q(13, 200)
    c, d = (1-theta**2)/(1+theta**2), 2*theta/(1+theta**2)
    assert c*c + d*d == 1
    rotations = (((1, 0), (0, 1)), ((c, d), (-d, c)))
    state = ((712, -122), (-122, 680))
    norm = sum(z*z for row in state for z in row)
    bits = (0, 1)

    def entry(i, j, k, l):
        return sum(rotations[i][k][a]*state[a][b]*rotations[j][l][b]
                   for a, b in product(bits, repeat=2))

    z = {(i, j, k, l): entry(i, j, k, l)
         for i, j, k, l in product(bits, repeat=4)}
    for i, j in product(bits, repeat=2):
        assert sum(z[i, j, k, l]**2 for k, l in product(bits, repeat=2)) == norm

    end = sum((z[i, 0, k, i]+z[i, 1, k, i])**2/((hi-1)/2+x*(k != i))
              for i, k in product(bits, repeat=2))
    other = sum((z[0, j, j, l]+z[1, j, j, l])**2/((hi-1)/2+x*(l != j))
                for j, l in product(bits, repeat=2))
    assert end == other
    weight = (1, r, 2/hi)
    edge = sum(weight[(i ^ k)+(i ^ l)]*z[i, i, k, l]**2
               for i, k, l in product(bits, repeat=3))
    gap = (end + other + edge)/norm - hi
    assert gap > Q(39, 100000)
    print("Lower bound on excess in the isolated inequality", gap)
    print("Both endpoint orders coincide. This is a test of the proposed proof.")


if __name__ == "__main__":
    check()

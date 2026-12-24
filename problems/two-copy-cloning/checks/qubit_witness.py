"""The scalar root and a physical witness, checked with integer arithmetic."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt


if not __debug__:
    raise SystemExit("Use Python without -O")

LOW = Q(571538751496186892, 10**18)
HIGH = LOW + Q(1, 10**18)
X = Q(91241656737675186719, 10**20)


def polynomial(l):
    return (32*l**8 + 32*l**7 - 640*l**6 - 939*l**5 + 2668*l**4
            + 3102*l**3 - 3956*l**2 - 1579*l + 256)


def bracket():
    assert polynomial(16*LOW-5) < 0 < polynomial(16*HIGH-5)
    for p in (LOW, HIGH):
        a = 16*p-5
        assert Q(414, 100) < a < Q(415, 100)
        square = (a+3)**2-8*(a+1)*X*X
        scale = 10**24
        k = isqrt(square.numerator*scale**2//square.denominator)
        g, h = Q(k, scale), Q(k+1, scale)
        assert 0 < g < h and g*g <= square < h*h
        target = a*(a*a-1)
        if p == LOW:
            assert target < 2*(1+X)*(3*a+1+g)
        else:
            # The concave function is bounded by its tangent at X.
            left = 2*(3*a+1+g-8*(a+1)*X*(1+X)/g)
            right = 2*(3*a+1+h-8*(a+1)*X*(1+X)/h)
            assert 2*(1+X)*(3*a+1+h) + max(abs(left), abs(right)) < target
    print("Unique root in score units between", LOW, HIGH)


def matrix(change=False):
    # Each local response is multiplied by L. The first two matrix
    # columns have a zero parity input, the last two have odd parity.
    n = 10**12
    y = (1-X)/(1+X)
    m = isqrt(n*n*y.numerator//y.denominator)
    c, d, L = n*n-m*m, 2*m*n, n*n+m*m
    assert c*c+d*d == L*L
    u = ((c, d), (d, -c))
    identity = [[int(x == y)*L for y in range(4)] for x in range(4)]

    def gate(alice, second):
        table = (u if not second else u[::-1])
        # Endpoint order is the original, physical two-bit order.
        columns = (0, 3, 2, 1) if alice else (0, 3, 1, 2)
        a = [[0]*4 for _ in range(4)]
        for r in (0, 1):
            a[columns[r]][r] = L
            for j in (0, 1):
                a[columns[2+r]][2+j] = table[r][j]
        for i, j in product(range(4), repeat=2):
            assert sum(row[i]*row[j] for row in a) == L**2*(i == j)
        return a

    Ap, Bp = gate(True, False), gate(False, False)
    Aq, Bq = gate(True, True), gate(False, True)
    if change:
        Aq = Ap
    # Rows of 2J in order R,A,B. Scale every column by L^2.
    table = []
    for r, a, b in product(range(4), repeat=3):
        i, j = divmod(r, 2)
        w = [identity[a][r]*identity[b][v] for v in range(4)]
        w += [Ap[a][2*i+k]*Bp[b][2*j+h] for k, h in product(range(2), repeat=2)]
        w += [Aq[a][2*j+k]*Bq[b][2*i+h] for k, h in product(range(2), repeat=2)]
        w += [identity[a][v]*identity[b][r] for v in range(4)]
        table.append(w)
    D = L**4
    G = [[sum(row[i]*row[j] for row in table) for j in range(16)] for i in range(16)]
    for i, j in product(range(16), repeat=2):
        if i//4 == j//4:
            assert G[i][j] == 4*D*(i == j)
    return G, D


def pivots(G, D, p):
    # Negative pivots of 16p I - (2J)^*(2J).
    H = [[16*p.numerator*D*(i == j) - p.denominator*G[i][j]
          for j in range(16)] for i in range(16)]
    result = []
    prev = 1
    for k in range(16):
        pivot = H[k][k]
        assert pivot
        result.append(prev*pivot < 0)
        for i in range(k+1, 16):
            for j in range(k+1, 16):
                H[i][j], rem = divmod(pivot*H[i][j]-H[i][k]*H[k][j], prev)
                assert not rem
        prev = pivot
    return sum(result)


if __name__ == "__main__":
    bracket()
    G, D = matrix()
    assert pivots(G, D, LOW) == 1 and pivots(G, D, HIGH) == 0
    print("Direct Bell contractions and both shifted inertia tests passed")
    G, D = matrix(True)
    assert pivots(G, D, LOW) == 0
    print("Changed response falls below the lower comparison")

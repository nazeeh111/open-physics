"""Finite integer reflection tests on the quaternion subgroup of SU(2)."""
from itertools import product
from fractions import Fraction
from random import Random


def mul(a, b):
    """±1 is the identity or its negative, ±2,±3,±4 code ±i,±j,±k."""
    s = 1 if a*b > 0 else -1
    x, y = abs(a)-1, abs(b)-1
    if x == 0 or y == 0:
        return s*(x+y+1)
    if x == y:
        return -s
    return (s if (x+1-y)%3 == 0 else -s)*(7-x-y)


def inv(a):
    return a if abs(a) == 1 else -a


def heat(a, b):
    g = mul(inv(a), b)
    return (3+2*(int(g == 1)-int(g == -1)))**2


def psd(A):
    B = [[Fraction(e) for e in row] for row in A]
    n = len(A)
    if any(B[i][j] != B[j][i] for i in range(n) for j in range(i)):
        return False
    for i in range(n):
        if B[i][i] < 0:
            return False
        if not B[i][i]:
            if any(B[i][j] for j in range(i+1, n)):
                return False
            continue
        for j, k in product(range(i+1, n), repeat=2):
            B[j][k] -= B[j][i]*B[i][k]/B[i][i]
    return True


def reflection(loop, invert):
    elements = tuple(u for u in range(-4, 5) if u)
    words = list(product(elements, repeat=2))
    K = [[0]*16 for _ in range(16)]
    for g in words:
        for h in ([g] if loop else words):
            w = heat(*g)*(1 if loop else heat(*h))
            def row(t):
                return [mul(mul(g[t], v), inv(h[t]) if invert else h[t])
                        for v in range(1, 5)]
            for j, (a, b) in enumerate(product(row(0), row(1))):
                i = (abs(a)-1)*4+abs(b)-1
                K[i][j] += w*(1 if a*b > 0 else -1)
    return psd(K)


def disagreements(rows):
    def horizontal(r):
        return sum(int(a != b) for a, b in zip(r, r[1:]+r[:1]))
    return sum(map(horizontal, rows))+sum(map(horizontal, zip(*rows)))


def chess(rng):
    count = 0
    for n in (4, 6, 8):
        for _ in range(24):
            z = [[rng.randrange(2) for _ in range(4)] for _ in range(n)]
            for i in range(n):
                x = z[i:]+z[:i]
                y, q = x[:n//2], x[n//2:]
                bound = 2*disagreements(x)
                new = disagreements(y+y[::-1])+disagreements(q+q[::-1])
                seams = sum(int(a != b) for a, b in zip(q[-1]+y[-1], y[0]+q[0]))
                assert bound-new == 2*seams
                assert 2*sum(map(sum, x)) == sum(map(sum, y+y[::-1]+q+q[::-1]))
                count += 1
    return count


def main():
    correct = [reflection(loop, True) for loop in (False, True)]
    incorrect = [reflection(loop, False) for loop in (False, True)]
    assert all(correct)
    assert not all(incorrect)
    print(f"Q8 PSD controls {correct}, missing inverse {incorrect}, "
          f"{chess(Random(769422))} chessboard reflections")


if __name__ == "__main__":
    main()

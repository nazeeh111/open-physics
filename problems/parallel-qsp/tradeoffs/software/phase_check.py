"""A rational disk and path for the one-query statistical transition."""
from fractions import Fraction as Q
from poly import add, sub, mul, scale, bernstein, subdivide, from_cheb, require

COEFFICIENTS = (0, 550, 97, 41, 20, 11, 6, 3, 1)
V = Q(29, 50)
GAIN = Q(1001, 1000)


def controls(coefficients=COEFFICIENTS, v=V):
    """Controls of (1-c+cd)(1-Y times the evaluation bound)."""
    m, d = v**2, v**3
    a = tuple(Q(j, 1000) for j in coefficients)
    x = from_cheb(a)
    y = from_cheb([(1 if j == 0 else 2) *
                   sum(u*w for u, w in zip(a, a[j:])) for j in range(len(a))])

    def sq(p):
        return mul(p, p)

    K = scale(sub(sq(add([1], y)), scale(sq(x), 4)), 1/(1-d))
    D = scale(sq(sub(add([d], y), scale(x, 2*m))), 1/(d-m*m))
    # Coefficients in the basis (1-c)^2, 2c(1-c), c^2.
    p0 = sub([1], y)
    p1 = sub([(1+d)/2], mul(y, add(y, scale(add(D, K), Q(1, 2)))))
    p2 = sub([d], mul(y, add(sq(y), scale(K, d))))
    return tuple(bernstein(p) for p in (p0, p1, p2))


def disk(rows, depth=0):
    low, middle, high = (Q(min(a), b) for a, b in rows)
    if (low > 0 and high > 0 and
            (middle >= 0 or middle**2 < low*high)):
        return 1
    require(depth < 20, "no verified disk bound")
    halves = [subdivide(a) for a, _ in rows]
    return sum(disk([(split[j], b << (len(a)-1))
                     for split, (a, b) in zip(halves, rows)], depth+1)
               for j in (0, 1))


def path(left=Q(0), right=Q(1), depth=0):
    # Im h(iu) >= u(550-41u²)/1000. Bound the factors separately.
    v = (550-41*right**2)/1000
    t = v*left
    a = 1+t*t/2-t**4/8
    require(0 < a and a*a <= 1+t*t, "square-root minorant")
    if (v*(t+a)**2/GAIN)**25 > right**6:
        return 1
    require(depth < 20, "no verified path bound")
    mid = (left+right)/2
    return path(left, mid, depth+1) + path(mid, right, depth+1)


if __name__ == "__main__":
    print("exact disk and path intervals", disk(controls()), path(), "gain", GAIN)

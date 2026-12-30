"""Certify two-term positive approximations to T_k^2 with integer arithmetic."""
import json
from functools import lru_cache
from pathlib import Path

DEGREES = (*range(4, 33), 48, 63, 64)
PERCENT = (1, 5, 25, 40)
RESERVE = 1 << 40
DATA = Path(__file__).with_name("mixtures.json")


def bits(k):
    return 3 * k + 80


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def mul(f, g):
    h = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            h[i + j] += a * b
    return h


def cheb(k, x, scale):
    """Return scale**k T_k(x/scale) exactly."""
    a, b = 1, x
    for _ in range(1, k):
        a, b = b, 2 * x * b - scale**2 * a
    return b


@lru_cache(None)
def baseline(k):
    """Enclose K(T_k)^2 using all positive roots, paired with their negatives."""
    m, scale = k // 2, 1 << 48
    lo = hi = 1 << (2 * k - 2)
    mesh = 1 << (k*k - 1).bit_length()
    step = scale // mesh
    prev, count = cheb(k, 0, mesh), 0
    for j in range(1, mesh + 1):
        val = cheb(k, j, mesh)
        if prev * val < 0:
            a, b = (j - 1) * step, j * step
            while a + 1 < b:
                mid = (a + b) // 2
                if prev * cheb(k, mid, scale) > 0:
                    a = mid
                else:
                    b = mid
            require(cheb(k, a, scale) * cheb(k, b, scale) < 0, "root bracket")
            lo *= (scale + a)**4
            hi *= (scale + b)**4
            count += 1
        prev = val
    require(count == m, "missing T_k root")
    return lo, hi, scale**(4 * m)


def shifted_cheb(k):
    """Coefficients of T_k(2t-1) in increasing powers of t."""
    a, b = [1], [-1, 2]
    for _ in range(1, k):
        c = mul([-2, 4], b)
        for j, v in enumerate(a):
            c[j] -= v
        a, b = b, c
    return b


def branch(k, rho, row):
    """Numerators of the response in t=x^2 and the squared singleton cost."""
    m, odd = divmod(k, 2)
    g = 1 << bits(k)
    require(type(row) is list and len(row) == 1 + m, "branch size")
    require(all(type(a) is int for a in row) and row[0] > 0, "branch entries")
    a, *roots = row
    f, cost = [a], a**2
    for r in roots:
        # r >= 0 encodes a real pair, r < 0 an imaginary pair.
        f = mul(f, [-r * abs(r), g**2])
        cost *= (g + r)**4 if r >= 0 else (g**2 + r**2)**2
    q = mul(f, f)
    if odd:
        q = mul(q, [rho**2, g**2])
        cost *= rho**2 + g**2
    return q, cost


def certify(k, d, rho, first, second):
    """Check error and cost, then return an outward-rounded ratio interval."""
    require(type(rho) is int and (rho > 0 if k % 2 else rho == 0), "parity")
    p, a = branch(k, rho, first)
    q, b = branch(k, rho, second)
    den = 1 << (2 * (k + 1) * bits(k))
    # Reference = (1 + (1 - 2 delta') T_k(2t - 1))/2.
    # delta' = d/100 - 1/RESERVE. Bound the residual by its coefficient norm.
    D = 100 * RESERVE
    C = (100 - 2 * d) * RESERVE + 200
    ref = [C * x for x in shifted_cheb(k)]
    ref[0] += D
    err = sum(abs(2 * D * (x + y) - den * z)
              for x, y, z in zip(p, q, ref, strict=True))
    require(err * (1 << 48) < 2 * D * den, "continuous error bound")
    lo, hi, scale = baseline(k)
    num = 100 * scale * (a + b)
    small = den * ((100 - 2 * d) * lo + d * scale)
    large = den * ((100 - 2 * d) * hi + d * scale)
    require(num < small, "no strict improvement")
    return (10**7 * num // large, 10**7 * num // small + 1)


def verify(rows):
    cases = [(k, d) for k in DEGREES for d in PERCENT]
    require(len(rows) == len(cases), "missing or additional cases")
    for (k, d), row in zip(cases, rows):
        require(type(row) is list and len(row) == 5, "invalid case")
        require(all(type(a) is int for a in row[:2]) and row[:2] == [k, d],
                "unexpected case")
        lo, hi = certify(*row)
        yield f"{k},{d},{lo // 10**7}.{lo % 10**7:07d},{hi // 10**7}.{hi % 10**7:07d}"


if __name__ == "__main__":
    result = list(verify(json.loads(DATA.read_text(encoding="ascii"))))
    print("degree,error_percent,cost_ratio_lower,cost_ratio_upper")
    print(*result, sep="\n")

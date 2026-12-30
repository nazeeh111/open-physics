"""Regenerate the dyadic proposals. The separate verifier uses no Decimal roots."""
from decimal import Decimal as D, localcontext
import json
import sys
from verify import DATA, DEGREES, PERCENT, RESERVE, bits, require, verify


def trig(x, first):
    """Sine for first=1 and arctangent for first=0 (Machin's formula)."""
    s = term = x
    j = 1
    while True:
        term *= -x * x
        j += 2
        if first:
            term /= j * (j - 1)
        v = s + (term if first else term / j)
        if v == s:
            return v
        s = v


def evaluate(p, x):
    v = p[-1]
    for a in reversed(p[:-1]):
        v = v * x + a
    return v


def roots(p, steps, final=True):
    """For simple real roots, consecutive critical points give brackets."""
    if len(p) == 2:
        return [-p[0] / p[1]]
    critical = roots([j * v for j, v in enumerate(p) if j], steps, False)
    # All outer roots in this dataset lie in the following interval.
    points = [-D(128)] + critical + [D(128)]
    out = []
    for a, b in zip(points, points[1:]):
        fa = evaluate(p, a)
        require(fa * evaluate(p, b) < 0, "unresolved critical interval")
        for _ in range(steps if final else 40):
            t = (a + b) / 2
            v = evaluate(p, t)
            if not v:
                a = b = t
                break
            if (v < 0) == (fa < 0):
                a = t
            else:
                b = t
        out.append((a + b) / 2)
    return out


def propose(k, d):
    n = bits(k)
    g = D(1 << n)
    with localcontext() as ctx:
        ctx.prec = n // 3 + 70
        pi = 16 * trig(D(1) / 5, 0) - 4 * trig(D(1) / 239, 0)
        delta = D(d) / 100 - 1 / D(RESERVE)
        c = 1 - 2 * delta
        u = delta / c
        e = (((u + 1).sqrt() + u.sqrt()).ln() / k).exp()
        sh, ch = (e - 1 / e) / 2, (e + 1 / e) / 2
        # Complex coefficients are stored as ordered pairs of Decimals.
        p = [(c.sqrt() * (1 << (k - 1)), D(0))]
        for j in range(1, 1 + k // 2):
            theta = (2 * j - 1) * pi / (2 * k)
            x, y = trig(pi / 2 - theta, 1) * ch, trig(theta, 1) * sh
            a, b = x*x - y*y, 2*x*y
            q = [(D(0), D(0))] + p
            for i, (v, w) in enumerate(p):
                r, s = q[i]
                q[i] = r - a*v + b*w, s - a*w - b*v
            p = q
        a, b = p[0]
        norm = (a*a + b*b).sqrt()
        U = [(x*a + y*b) / norm for x, y in p]
        V = [(y*a - x*b) / norm for x, y in p]
        require(V[0] == 0, "rotation")

        def encode(f, zero):
            r = roots(f[zero:], n + 32)
            signed = [round(g * abs(t).sqrt()) * (-1 if t < 0 else 1) for t in r]
            return [round(g * abs(f[-1]))] + [0] * zero + signed

        return [k, d, round(g * sh) if k % 2 else 0, encode(U, 0), encode(V, 1)]


if __name__ == "__main__":
    rows = [propose(k, d) for k in DEGREES for d in PERCENT]
    list(verify(rows))
    text = "[\n" + ",\n".join(json.dumps(row) for row in rows) + "\n]\n"
    if sys.argv[1:] == ["--check"]:
        require(DATA.read_text(encoding="ascii") == text, "different dyadic data")
        print(f"Reproduced and verified {len(rows)} cases.")
    elif not sys.argv[1:]:
        sys.stdout.write(text)
    else:
        raise SystemExit("usage: python3 generate.py [--check]")

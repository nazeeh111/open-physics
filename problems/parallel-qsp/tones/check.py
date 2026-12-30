"""Independent real cosine calculation for the frequency-4096 certificate.

No floating point, complex Fourier transform, polynomial package or solver
imports. Optional local record verification uses the same entry point.
"""

import json
import sys
from hashlib import sha256
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
N = 65536
B = 4300
D = 1 << 300
G = 1 << 22
C = 1 << 96
W = 1 << 32
RAW = "af2168f19c8db03b6d2b2643d4916db11e22199008a4435a113e1fbed94c7242"
CLAIM = "At frequency 4096 both cosine-filter contrasts certify the stated trial and weighted-price inequalities at trace bias 0.001, under the rank-three and cyclic-band bounds in the paper."


def need(ok, why):
    if not ok:
        raise ValueError(why)


def cosine_grid(n):
    """Enclose cos(2 pi j/n) on the first quadrant using only half angles."""
    if n == 4:
        return [(D, D), (0, 0)]
    old = cosine_grid(n // 2)
    row = [(D, D)]
    for j in range(1, n // 4):
        if j <= n // 8:
            l, h = old[j]
        else:
            h, l = (-x for x in old[n // 4 - j])
        row.append((isqrt((D + l) * D // 2), isqrt((D + h) * D // 2) + 1))
    row.append((0, 0))
    return row


def dct(data, grid):
    """Unweighted closed cosine sums through n/2, with uniform error."""
    n = 2 * (len(data) - 1)
    if n == 2:
        a, b = data
        return [a + b, a - b], 0
    h = n // 2
    k = h // 2
    even = [data[j] + data[h - j] for j in range(k)] + [data[k]]
    odd = []
    local = 0
    for j in range(k):
        a = data[j] - data[h - j]
        lo, hi = grid[j * (N // n)]
        odd.append(a * lo // D)
        local += abs(a) * (hi - lo) // D + 2
    y, u = dct(even, grid)
    z, v = dct(odd + [0], grid)
    out = [0] * (h + 1)
    out[::2] = y
    out[1] = z[0]
    for i in range(1, k):
        out[2 * i + 1] = 2 * z[i] - out[2 * i - 1]
    return out, max(u, h * (v + local))


def residual(c):
    need(
        len(c) == B // 2 and c[-1] and sum(c[::2]) - sum(c[1::2]) == C, "normalization"
    )
    # For n>j>=0 even the coefficient of T_j in T_n'' is n(n²-j²),
    # with the coefficient halved at j=0.
    m1 = m3 = err = 0
    for i in reversed(range(len(c))):
        j = 2 * i
        dd = m3 - j * j * m1
        if i == 0:
            dd //= 2
        err += abs(dd + 4096**2 * c[i])
        m1 += j * c[i]
        m3 += j**3 * c[i]
    need(G * err <= 2 * C, "residual")
    return err


def values(c, grid):
    a = [0] * (N // 2 + 1)
    a[:B:2] = [x * (D // C) for x in c]
    samples, err = dct(a, grid)
    need(err * 2**80 < D, "resolution")
    for (l, h), v in zip(grid[: N // 4], samples):
        # Symmetric raw interval for |C| then multiply by monotone damping.
        need(0 < l <= h <= D, "quadrant")
        small = max(0, abs(v) - err) * (G * D * D - h * h) // (G * D * D)
        large = (abs(v) + err) * (G * D * D - l * l) // (G * D * D) + 1
        fee = max(3 * D, 2 * D**2 // l + 1 - D)
        yield l * small**4 // D**4, h * large**4 // D**4 + 1, fee


def prove(weights, grid, samples, r, claims):
    need(len(weights) == N // 4 and not sum(weights), "weights")
    sig = 0
    for w, (l, h, fee) in zip(weights, samples, strict=True):
        sig += 1000 * w * (l if w >= 0 else h) - abs(w) * (fee + 8000 * (D // G))
    need(sig > 0, "contrast")
    q, err = dct([w * (D // W) for w in weights] + [0] * (N // 4 + 1), grid)
    need(err * 2**80 < D and q[0] == 0, "frequency bounds")

    # Scale a threshold for |L| by D. The trial ceiling is at least
    # claimed when 73780 times the square exceeds claimed minus one.
    def price(v2, d):
        right = v2 * (1000 * W) ** 2
        need(73780 * sig * sig > (claims[0] - 1) * right, "trial floor")
        need(sig * sig * (1 + d) * 10**8 >= claims[1] * right, "weighted floor")

    a = [abs(q[1]) + err]
    a.extend(
        (abs(q[2 * j - 1] + q[2 * j + 1]) + 1) // 2 + err for j in range(1, N // 4)
    )
    a.append(abs(q[-2]) + err)
    s = r * B
    off = max(abs(v) for j, v in enumerate(a) if j <= s // 2 or j > s)
    all_words = (max(a) + off + 1) // 2
    price(all_words**2, B + 1)
    current = a[0]
    price(current**2, 0)
    norm = 0
    for j in range(1, B + 1):
        current = max(current, a[2 * j], a[2 * j - 1])
        norm += 2 * sum((abs(q[r * j - i]) + err) ** 2 for i in range(r))
        price(min(current, all_words) ** 2, j)
        price(norm, j)


def verify(request):
    need(request["objective"] == (HERE / "objective.md").read_text(), "objective")
    reply = request["response"]
    need(reply["claim"] == CLAIM, "claim")
    bounds = reply["certificate"]
    need(type(bounds) is list and len(bounds) == 2, "budgets")
    for row in bounds:
        need(
            type(row) is list and len(row) == 2 and all(type(n) is int for n in row),
            "bound type",
        )
    need(
        bounds == [[28881610, 46270076893519], [2972116, 9510930285508]],
        "stated lower prices",
    )
    raw = (HERE / "tone-4096.json").read_bytes()
    need(sha256(raw).hexdigest() == RAW, "record")
    doc = json.loads(raw)
    need((doc["frequency"], doc["grid"]) == (4096, N), "case")
    e = residual(doc["even"])
    grid = cosine_grid(N)
    samples = list(values(doc["even"], grid))
    for r, bound in enumerate(bounds, 1):
        prove(doc["duals"][r - 1], grid, samples, r, bound)
    return {
        "status": "verified",
        "verified_claim": CLAIM,
        "detail": f"Residual numerator {e} over 2^96. Two contrasts checked by real half-angle recursion at 16,384 positive points for all 4,301 charges through 4,300 and the entire tail.",
    }


if __name__ == "__main__":
    try:
        print(json.dumps(verify(json.load(sys.stdin))))
    except (ValueError, TypeError, KeyError, ArithmeticError, OSError) as exc:
        print(json.dumps({"status": "unresolved", "detail": str(exc)}))

"""Direct physical binary commutator transforms, no orbit-polynomial formula."""

N = 4**7


def wt(a):
    return ((a | (a >> 1)) & 0x1555).bit_count()


def xz(a):
    return ((a << 1) & 0x2AAA) | ((a >> 1) & 0x1555)


def comm(a, b):
    return (a & xz(b)).bit_count() % 2


def chars(g):
    F = [0] * N
    for x, t in g.items():
        F[xz(x)] = t
    j = 1
    while j < N:
        for i in range(N):
            if i & j:
                continue
            a, b = F[i], F[i + j]
            F[i] = a + b
            F[i + j] = a - b
        j *= 2
    return F


def matrix(D, qx, bx, jx, group, tau, nvar):
    a, b = chars(bx), chars(jx)
    out = [0] * nvar
    bad = out[:]
    for x, i in group.items():
        out[i] += D * qx.get(x, 0) + a[x] + tau[x] * b[x]
        bad[i] += D * qx.get(x, 0) + a[x] + b[x]
    print("spin negative control", sum(x != y for x, y in zip(out, bad)), flush=True)
    assert out != bad
    return out


def word(letters):
    return sum(x * (4**j) for j, x in enumerate(letters))


def expand(case, data):
    q = {}
    direct = {}
    s = {}

    def add(k, x, w, y=None):
        def put(t, idx, v):
            t[idx] = t.get(idx, 0) + v

        if k in ("mixed", "cap", "anti"):
            put(q, 0, w)
        if k in ("sq", "mixed"):
            put(q, x, w)
        if k in ("anti", "cap", "rank"):
            put(q, x, -w)
        if k == "anti":
            assert comm(x, y)
            put(q, y, -w)
        if k == "F":
            put(direct, x, w)
        if k == "J":
            put(s, x, w)
        if k == "rank":
            put(direct, x, 3 * w)
        if k == "mixed":
            put(direct, x, -2 * w)
        if k == "zero":
            put(direct, 0, w)
            put(direct, x, -w)
        assert k in ["mixed", "cap", "anti", "sq", "F", "J", "rank", "zero"]

    if case == "r4":
        # Canonical class by explicit local action on each physical string.
        reps = [
            word([1] * a + [3] * b + [0] * (4 - a - b) + [1] * c)
            for a in (0, 2, 4)
            for b in range((4 - a) // 2 + 1)
            for c in range(4)
        ]
        S = word([3] * 4)
        group = {}
        tau = {}
        for x in range(N):
            if comm(x, S):
                continue
            a = sum((x >> (2 * j) & 3) in (1, 2) for j in range(4))
            b = min(wt(x & 255), wt((x ^ S) & 255)) - a
            c = wt(x >> 8)
            y = word([1] * a + [3] * b + [0] * (4 - a - b) + [1] * c)
            group[x] = reps.index(y)
            tau[x] = (-1) ** wt(x)
        assert len(group) == 8192
        D = 128
        for w, t in data["neg"]:
            assert all(c in "049" for c in w[:4]) and all(c in "03" for c in w[4:])
            x = word([{"0": 0, "4": 1, "9": 3, "3": 1}[c] for c in w])
            assert not comm(S, x) and wt(x) <= 2
            add("rank", x, t)
        for k, i, w in data["upper"]:
            add(k, reps[i], w)
        return matrix(D, q, direct, s, group, tau, len(reps))
    names = {
        0: ("Z00ZZZZ", "0ZZZZXX"),
        1: ("0ZZZZZZ", "ZZZXXXX"),
        2: ("Z0ZZZZZ", "0ZZXXXX"),
        4: ("00ZZZZZ", "0ZZXXXX"),
    }
    a1, a2 = (word(["0XYZ".index(c) for c in v]) for v in names[case])
    assert not comm(a1, a2)
    H = [
        t
        for t in range(N)
        if not comm(t, a1) and not comm(t, a2) and t < min(t ^ a1, t ^ a2, t ^ a1 ^ a2)
    ]
    assert len(H) == 1024
    tau = {}
    D = 32
    for x, h in enumerate(H):
        g = 1
        b = 0
        for j in range(10):
            if x >> j & 1:
                p = H[1 << j]
                g *= data["tau"][j] * (-1) ** wt(p)
                b ^= p
        assert b == h
        tau[h] = g * (-1) ** wt(h)
    maps = []
    for g in data["gen"]:
        row = []
        for x in range(1024):
            y = 0
            for k, e in enumerate(g):
                if x >> k & 1:
                    y ^= e
            row.append(y)
        maps.append(row)
    rep = list(range(1024))
    while True:
        rr = [min(rep[x], min(rep[g[x]] for g in maps)) for x in range(1024)]
        if rr == rep:
            break
        rep = rr
    idx = sorted(set(rr))
    group = {h: idx.index(rep[x]) for x, h in enumerate(H)}
    for x, t in data["neg"]:
        h = H[x]
        assert min(wt(h), wt(h ^ a1), wt(h ^ a2), wt(h ^ a1 ^ a2)) <= 2
        add("rank", h, t)
    for k, *extra, t in data["upper"]:
        add(k, H[extra[0]], t, H[extra[-1]])
    return matrix(D, q, direct, s, group, tau, len(idx))

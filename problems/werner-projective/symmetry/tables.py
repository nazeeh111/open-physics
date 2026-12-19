from algebra import (
    PI,
    B,
    F,
    U,
    ceil,
    errors,
    floor,
    moments,
    need,
    parse_E,
    psd,
    startup,
)

SCALE = 1 << 50
GG = 1 << 48


def write(x, out, e=F(0)):
    print(floor((x - e) * SCALE), ceil((x + e) * SCALE), file=out)


def header(out):
    A = startup()
    write(PI / 2, out, F(1, 10**29))
    for M in (B, A):
        for row in M:
            for x in row:
                write(x, out)


def grid(n):
    return (
        [0, 55, 210, 740, 2270]
        + [5000 + 90000 * i // n for i in range(n + 1)]
        + [98800, 99920, 100000]
    )


def chunk(out, idx, t):
    s = t["s"]
    h = t["h"]
    a, b, g, u = [F(t[k], U) for k in ("g0", "beta", "g", "gamma")]
    E = parse_E(t["E"])
    psd(s, E, a, g)
    need(abs(b) < 2 and abs(u) < 2)
    R, Y, V, M = moments(s, h, b, u)
    n = t["x"]
    k = grid(t["w"])
    e = F(1, 10**15)
    eps, tau = errors(h, M, n, F(max(y - x for x, y in zip(k, k[1:])), 100000))
    print(idx, s, n, len(k) - 1, len(h), ceil(eps * SCALE), ceil(tau * SCALE), file=out)
    print(*k, file=out)
    for z in h:
        write(F(z, U), out)
    for row in M:
        for z in row:
            write(z, out, e)
    for mat in E:
        for row in mat:
            for z in row:
                write(z, out)
    return (R, Y, V, M, eps, tau)

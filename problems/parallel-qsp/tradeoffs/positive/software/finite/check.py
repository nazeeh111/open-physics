"""Replay certificates, cross-check root conventions, and test bad inputs."""
import json
from verify import DATA, bits, branch, certify, require, verify


def cross_check(k, rho, row):
    """Evaluate as separate Gaussian linear factors, without polynomial products."""
    g = 1 << bits(k)
    roots = [(0, rho)] if k % 2 else []
    for r in row[1:]:
        for v in (r, -r):
            roots.append((v, 0) if r >= 0 else (0, v))
    require(len(roots) == k, "degree")
    q, cost = branch(k, rho, row)
    direct = row[0]**2
    for a, b in roots:
        direct *= max((g + a)**2 + b**2, (g - a)**2 + b**2)
    require(cost == direct, "endpoint product")
    for x, y in ((-1, 1), (-2, 5), (0, 1), (3, 7), (1, 1)):
        real, imag = row[0], 0
        for a, b in roots:
            u, v = g * x - a * y, -b * y
            real, imag = real * u - imag * v, imag * u + real * v
        expanded = sum(t * x**(2*j) * y**(2*(k-j)) for j, t in enumerate(q))
        require(real**2 + imag**2 == expanded, "direct evaluation")


def must_fail(call, reason):
    try:
        call()
    except ValueError as exc:
        require(str(exc) == reason, f"unexpected rejection: {exc}")
        return
    raise ValueError(f"accepted a bad input: {reason}")


def main():
    data = json.loads(DATA.read_text(encoding="ascii"))
    expected = DATA.with_name("ratios.csv").read_text(encoding="ascii").splitlines()
    require(list(verify(data)) == expected[1:], "reported intervals")
    for k, d, rho, p, q in data:
        if d == 40 and k in (4, 5, 6, 15, 16, 32, 63, 64):
            cross_check(k, rho, p)
            cross_check(k, rho, q)
    k, d, rho, p, q = data[0]
    must_fail(lambda: list(verify(data[:-1])), "missing or additional cases")
    must_fail(lambda: list(verify(data[::-1])), "unexpected case")
    must_fail(lambda: certify(k, d, 1, p, q), "parity")
    must_fail(lambda: certify(k, d, rho, p[1:], q), "branch size")
    must_fail(lambda: certify(k, d, rho, [True, *p[1:]], q), "branch entries")
    bad = [2 * p[0], *p[1:]]
    must_fail(lambda: certify(k, d, rho, bad, q), "continuous error bound")
    print(f"Verified {len(data)} intervals, 16 root products and 6 rejections.")


if __name__ == "__main__":
    main()

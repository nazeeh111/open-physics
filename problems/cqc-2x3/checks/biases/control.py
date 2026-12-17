"""Check an altered truncation against an exact negative determinant.
Only the verifier's truncation is changed, in memory.
"""

from fractions import Fraction as F
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O or -OO")
u, v = F(977, 1000), F(213, 1000)
s = u * u + v * v
d = F(17, 100)
lam = 1 + d**2 + 2 * d / 3 * (1 + F(6, 19))
B = -d / lam
a = d * d / lam - F(1, 500) - 1 / (1 - u * u) + (360000 * u**2 - 210000 * u**4) / 10**6
c = (
    1 / lam
    - 1
    - F(1, 500)
    - 1 / (1 - v * v)
    - (179616 * v**2 - 199168 * v**4 + 89838 * v**6 - 20286 * v**8) / 10**6
)
assert u + v == F(119, 100) and s < 1
for n in (32, 80):
    h = sum(s**j / (2 * j + 1) for j in range(n))
    k = sum(2 * j * s ** (j - 1) / (2 * j + 1) for j in range(1, n))
    det = (a + h + k * u * u) * (c + h + k * v * v) - (B + k * u * v) ** 2
    print(n, "determinant times 1000 enclosed by", det * 1000 // 1, -(-det * 1000 // 1))
    assert (det > 0) == (n == 80)
    assert (det * 1000 // 1) == (-10357 if n == 32 else 46466)
source = Path(__file__).with_name("independent.py").read_text()
assert source.count("N = 80") == 1
scope = {"__name__": "control"}
exec(source.replace("N = 80", "N = 32"), scope)
try:
    scope["curvature"]()
except AssertionError as failure:
    x, y, z, w, depth = failure.args[0]
    assert depth == 24
    print("Expected rejection of N=32 at subdivision depth", depth)
else:
    raise AssertionError("Failed to detect non-PSD control")

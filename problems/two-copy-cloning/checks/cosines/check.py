"""Check the whole cubic identity and all multiplier signs, with no floating point."""
from fractions import Fraction as F
from pathlib import Path
import sys
from runpy import run_path

comparison = run_path(str(Path(__file__).with_name("blocks.py")))["comparison"]


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def poly(x):
    return x**3 - 17*x*x - 4*x + 4


def isolate():
    left, right = F(38, 100), F(39, 100)
    require(poly(left) > 0 > poly(right), "invalid initial bracket")
    for _ in range(140):
        mid = (left + right) / 2
        if poly(mid) > 0:
            left = mid
        else:
            right = mid
    require(poly(left) > 0 > poly(right), "invalid final bracket")
    return left, right


LOW, HIGH = isolate()


class Number:
    """Coefficients in 1, t, t^2 with t^3 = 17 t^2 + 4 t - 4."""

    def __init__(self, a=0, b=0, c=0):
        self.parts = (F(a), F(b), F(c))

    def __bool__(self):
        return any(self.parts)

    def __add__(self, other):
        if not isinstance(other, Number):
            other = Number(other)
        return Number(*(a + b for a, b in zip(self.parts, other.parts, strict=True)))

    __radd__ = __add__

    def __neg__(self):
        return Number(*(-v for v in self.parts))

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if not isinstance(other, Number):
            return Number(*(a * other for a in self.parts))
        a, b, c = self.parts
        d, e, f = other.parts
        high = c*f
        mid = b*f + c*e + 17*high
        return Number(a*d - 4*mid, a*e + b*d + 4*mid - 4*high,
                      a*f + b*e + c*d + 17*mid + 4*high)

    __rmul__ = __mul__

    def inverse(self):
        # The three columns of multiplication by this element.
        a, d, g = self.parts
        b, e, h = (self * Number(0, 1)).parts
        c, f, i = (self * Number(0, 0, 1)).parts
        x, y, z = e*i - f*h, f*g - d*i, d*h - e*g
        det = a*x + b*y + c*z
        require(det != 0, "inverse of zero")
        answer = Number(x/det, y/det, z/det)
        require(not (answer * self - 1), "incorrect field inverse")
        return answer

    def lower(self):
        return sum(v * (LOW if v >= 0 else HIGH)**i for i, v in enumerate(self.parts))


def psd(matrix):
    """Use exact Schur complements, checking the entire row at a zero pivot."""
    rows = [row[:] for row in matrix]
    n = len(rows)
    positive = 0
    for i in range(n):
        p = rows[i][i]
        if not p:
            require(not any(rows[i][i:]), "nonzero row at a zero pivot")
            continue
        require(p.lower() > 0, "uncertified pivot")
        positive += 1
        inverse = p.inverse()
        for a in range(i+1, n):
            if rows[i][a]:
                w = rows[i][a] * inverse
                for b in range(a, n):
                    if rows[i][b]:
                        rows[a][b] = rows[a][b] - w * rows[i][b]
    return positive


def decode(line, count):
    denominator, *fields = map(int, line.split())
    require(denominator > 0 and len(fields) == 3*count, "bad coefficient line")
    return [Number(*(F(t, denominator) for t in fields[j:j+3])) for j in range(0, len(fields), 3)]


def triangular(line, n):
    values = iter(decode(line, n*(n+1)//2))
    out = [[None]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1):
            out[i][j] = out[j][i] = next(values)
    return out


def verify(lines):
    blocks, equations, goal = comparison()
    require(len(blocks) == 18 and len(equations) == 112, "unexpected comparison")
    require(len(lines) == len(blocks)+1, "wrong number of lines")
    total = {}

    def add(number, form):
        for key, value in form.items():
            require(isinstance(value, (int, F)), "nonrational coefficient")
            total[key] = total.get(key, Number()) + number * value

    t = Number(0, 1)
    s = 2 * t.inverse()
    d = (s - 1 - t) * F(1, 2)
    require(not ((s - 1)*d - 8), "cubic identity")
    factors = (s, Number(-4), -d, d*(2*(s+1)).inverse(), Number(F(-1, 2000)))
    for number, form in zip(factors, goal, strict=True):
        add(number, form)

    ranks = []
    for block, line in zip(blocks, lines[:-1], strict=True):
        matrix = triangular(line, len(block))
        ranks.append(psd(matrix))
        for i, row in enumerate(block):
            for j, form in enumerate(row):
                require(block[j][i] == form, "asymmetric moment matrix")
                add(-matrix[i][j], form)
    for number, row in zip(decode(lines[-1], len(equations)), equations, strict=True):
        add(-number, row)
    failed = [key for key, value in total.items() if value]
    require(not failed, "identity fails at " + str(failed[:2]))
    return [len(block) for block in blocks], ranks, len(total), len(equations)


if __name__ == "__main__":
    source = Path(__file__).with_name("multipliers.txt")
    if len(sys.argv) == 2:
        source = Path(sys.argv[1])
    sizes, ranks, count, neq = verify(source.read_text(encoding="ascii").splitlines())
    print("orders", *sizes)
    print("ranks", *ranks)
    print(sum(ranks), "positive pivots and", sum(sizes) - sum(ranks), "zero pivots with zero row")
    print(neq, "equalities and", count, "scalar coefficients checked exactly")

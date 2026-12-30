"""Four minimum weights for the quartic (2*x**2 - 1)**2 on [-1,1].

Use exact fractions to enclose each formula derived in README.md.
"""
import argparse
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

HALF = F(1, 2)
LABELS = ("One product", "Positive sum", "Signed sum", "Signed sum")


def root(v):
    scale = 1 << 96
    k = isqrt(v.numerator * scale**2 // v.denominator)
    a = F(k, scale)
    return a, a if a*a == v else F(k+1, scale)


def weights(error):
    d = F(error)
    if not 0 <= d <= HALF:
        raise ValueError("use a tolerance in [0,1/2]")
    if d == HALF:
        return [(d, d)]*4
    c = 1 - 2*d
    s, S = root((1 - d)/c)
    single = c*(1 + root(1+s)[0])**4, c*(1 + root(1+S)[1])**4
    r, R = root(min(F(1), (1 - d)/(2*c)))
    signed = 9*c + d

    def positive(v):
        # v+1/v is decreasing on (0,1].
        return signed + 8*c*(1 + v + 1/v)

    if d <= F(1, 12):
        extra = (9 - 35*d,)*2
    elif d <= F(4, 27):
        t, T = root(27*d/4)
        extra = 5 - d - 2*T + 2/T, 5 - d - 2*t + 2/t
    else:
        a, b = F(1, 3), HALF
        for _ in range(100):
            v = (a+b)/2
            if 2*v*v*(1-v)**2 <= d*(1-3*v*v):
                a = v
            else:
                b = v

        def spare(v):
            # Its derivative has the sign of -2+6v-6v**2.
            return 1 - d + 8*(1-2*v)/(1-3*v*v)

        extra = spare(b), spare(a)
    return [single, (positive(R), positive(r)), (signed, signed), extra]


def digits(v, places, upper=False):
    scale = 10**places
    n = -((-v*scale)//1) if upper else (v*scale)//1
    return f"{n//scale}.{n%scale:0{places}d}"


def rounded(pair, places):
    # Draw a rounded value only if both endpoints agree.
    a, b = (digits(v + F(1, 2*10**places), places) for v in pair)
    if a != b:
        raise ArithmeticError("ambiguous rounding")
    return a


def grid():
    return sorted({(1 - F(i, 128)**4)/2 for i in range(129)} |
                  {F(1, 4), F(1, 12), F(4, 27), F(1, 3)})


def chart(table):
    svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="1120" height="526" '
           'viewBox="0 0 1120 526" role="img" aria-labelledby="title desc">',
           '<title id="title">Four minimum weights for one quartic</title>',
           '<desc id="desc">For every error strictly between zero and one half, '
           'one product costs more than a positive sum, a positive sum more '
           'than a signed sum, and a signed sum with two slots more than one '
           'with three.</desc>',
           '<rect width="1120" height="526" rx="16" fill="#f7f8f4"/>',
           '<g font-family="Arial, Helvetica, sans-serif" fill="#163047">']
    add = svg.append

    def label(x, y, value, size=19, more=""):
        add(f'<text x="{x}" y="{y}" font-size="{size}" {more}>{value}</text>')

    bold = 'font-weight="bold"'
    right = 'text-anchor="end"'
    center = 'text-anchor="middle"'
    label(38, 47, "Four ways to approximate the same quartic", 30, bold)
    label(40, 82, "Minimum total weight", 20, bold)
    ink = ("#1b466b", "#a24617", "#006b63", "#754899")
    dash = ("", "10 5", "", "4 4")
    samples = {d: [rounded(pair, 6) for pair in row] for d, row in table.items()}
    for y in (0, 10, 20, 30):
        line = 438 - 10*y
        add(f'<path d="M77 {line}H627" stroke="#ccd6d7"/>')
        label(63, line+7, str(y), 18, right)
    add('<path d="M77 98V438H627" fill="none" stroke="#8296a0"/>')
    for j in range(6):
        label(77+j*110, 466, f"0.{j}" if j else "0", 18, center)
    label(352, 502, "Allowed uniform error", 20, center)
    add('<path d="M352 100V438" stroke="#667886" stroke-dasharray="3 5"/>')
    add('<rect x="670" y="81" width="416" height="366" rx="14" fill="#fff"/>')
    label(694, 123, "At error 0.25", 24, bold)
    label(694, 166, "Response", 17, bold)
    label(953, 166, "Slots", 17, center+" "+bold)
    label(1063, 166, "Weight", 17, right+" "+bold)
    for j, color in enumerate(ink):
        stroke = f'stroke="{color}" stroke-width="3.6" fill="none"'
        if dash[j]:
            stroke += f' stroke-dasharray="{dash[j]}"'
        points = " ".join(f"{77+1100*float(d):.4f},{438-10*float(row[j]):.4f}"
                          for d, row in samples.items())
        add(f'<polyline points="{points}" {stroke}/>')
        y = 202+j*53
        add(f'<path d="M693 {y-6}h39" {stroke}/>')
        label(745, y, LABELS[j], 20)
        label(953, y, "3" if j == 3 else "2", 20, center)
        label(1063, y, rounded(table[F(1, 4)][j], 3), 20, right+" "+bold)
        mark = 438-10*float(samples[F(1, 4)][j])
        add(f'<circle cx="352" cy="{mark:.4f}" r="4.8" fill="{color}" '
            'stroke="white" stroke-width="1.5"/>')
    label(694, 412, "Each slot uses a squared affine factor.", 18)
    add('</g></svg>')
    return "\n".join(svg) + "\n"


def verify():
    table = {d: weights(d) for d in grid()}
    for d, row in table.items():
        if any(not 0 <= b-a < F(1, 10**22) for a, b in row):
            raise ArithmeticError(d)
        if 0 < d < HALF:
            if any(row[j][0] <= row[j+1][1] for j in range(3)):
                raise ArithmeticError(("order", d))
        elif d == 0:
            if not (row[0][0] <= row[1][1] and row[1][0] <= row[0][1]
                    and row[2] == row[3] == (9, 9)):
                raise ArithmeticError(d)
        elif row != [(HALF, HALF)]*4:
            raise ArithmeticError(d)
    if not (F("3.4929146720") < table[F(1, 4)][-1][0]
            <= table[F(1, 4)][-1][1] < F("3.4929146721")):
        raise ArithmeticError("spare-slot certificate")
    return table


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("error", type=F, nargs="?", default=F(1, 4))
    p.add_argument("--svg", action="store_true", help="send the figure to stdout")
    opt = p.parse_args()
    if not 0 <= opt.error <= HALF:
        p.error("use a tolerance in [0,1/2]")
    table = verify()
    svg = chart(table)
    if opt.svg:
        print(svg, end="")
        return
    if svg != Path(__file__).with_name("quartic.svg").read_text(encoding="utf-8"):
        raise ArithmeticError("figure differs")
    print(f"Verified {len(table)} rows and the figure. Error {opt.error}")
    for j, (a, b) in enumerate(weights(opt.error)):
        count = 3 if j == 3 else 2
        print(f"{LABELS[j]:13} {count} slots  [{digits(a,12)}, {digits(b,12,True)}]")


if __name__ == "__main__":
    main()

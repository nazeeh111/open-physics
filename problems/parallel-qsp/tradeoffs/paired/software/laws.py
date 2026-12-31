"""Certify the transition and the printed table using rational inequalities."""
from argparse import ArgumentParser
from fractions import Fraction as F
import json
from math import expm1, factorial, log, sqrt
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
CASES = HERE / "cases" / "laws.json"
TABLE = (HERE.parent if HERE.name == "anc" else HERE) / "table.tex"
DEGREES = (4, 8, 16, 32, 64, 128, 512, 770, 772, 1024, 4096)
SCALE = 10**11


def need(test, context):
    if not test:
        raise ArithmeticError(context)


def pair_ratio(a):
    eta = 2*a*a - F(27, 25)
    need(0 < eta < F(2, 5), ("eta", a))
    D = a*a + F(1, 25)
    return D*D/(D*D - eta)


def endpoint_ratio(a):
    return ((1+a)**2 + F(1, 25))/((1-a)**2 + F(1, 25))


def small_log(x):
    """Natural log for 1 <= x <= 2 with a positive geometric tail."""
    need(1 <= x <= 2, x)
    u = (x-1)/(x+1)
    n = 21
    partial = 2*sum(u**(2*i+1)/(2*i+1) for i in range(n))
    return partial, partial + 2*u**(2*n+1)/((2*n+1)*(1-u*u))


def bounds(x):
    x = F(x)
    need(x >= 1, x)
    k = 0
    while x > 2:
        x /= 2
        k += 1
    return tuple(v+k*w for v,w in zip(small_log(x), small_log(F(2))))


def rounded(lo, hi, places=6):
    scale = 10**places
    a = (lo*scale+F(1, 2))//1
    b = (hi*scale+F(1, 2))//1
    need(a == b, ("uncertain rounding", a, b))
    return f"{a//scale}.{a%scale:0{places}d}"


def transition():
    need(F(13,5)**3 > 4**2, "endpoint calibration")
    need(sum(F(1,factorial(j)) for j in range(5)) > F(8,3), "attenuation")
    D = F(39, 50)
    need((D*D/(D*D-F(2,5)))**5 > 3**2, "interior calibration")
    need((F(5,6)/(2*D*D)) > F(1,2), "interior maximum")
    for q, v, forward in ((770, 735835, True), (772, 735834, False)):
        a = F(v, 10**6)
        R = pair_ratio(a)**(2*q-1)
        B = endpoint_ratio(a)**(2*q-1)
        if forward:
            need(R < q*q and B > q**q, q)
        else:
            need(R > q*q and B < q**q, q)
        print("verified strict power comparisons", q, "at", a)


def row(q, low, high):
    a, b = F(low, SCALE), F(high, SCALE)
    need(a < b and b*b < F(26,25), ("a bracket", q))
    need(pair_ratio(a)**(2*q-1) < q*q < pair_ratio(b)**(2*q-1), q)
    E = [F(q, 2*(2*q-1))*v for v in bounds(2*q)]
    H = [F(q, 2*(2*q-1))*v for v in bounds(q)]
    J = [bounds(endpoint_ratio(a))[0]/4, bounds(endpoint_ratio(b))[1]/4]
    if q <= 770:
        need(J[0] > H[1]/2, ("first regime", q))
        optimum = [3*h/4 for h in H]
        counts = "0,2"
    else:
        need(J[1] < H[0]/2, ("second regime", q))
        optimum = [(h+j)/2 for h,j in zip(H, J)]
        counts = "0,1"
    return {"degree": q, "a_units": [low, high], "endpoint": rounded(*E),
            "interior": rounded(*optimum), "counts": counts,
            "ratio": rounded(J[0]/H[1], J[1]/H[0], 3)}


def seed(q):
    # Floating point proposes a bracket only. All acceptance is exact.
    z = -expm1(-log(q)/(q-.5))
    mid = sqrt(1.16/(1+sqrt(1-1.16*z))-.04)
    return round(mid*SCALE)-2, round(mid*SCALE)+2


def odd_seed(q):
    low, high = seed(q)
    a = (low+high)/(2*SCALE)
    x,y = 0., .5
    for _ in range(40):
        t = .5*(x+y)
        if q*t*(t*t+.04-a*a)+a*(a*a+.04-t*t) > 0:
            x=t
        else:
            y=t
    # Inflate the proposed bracket to make the sign checks robust.
    return low, high, round(t*SCALE)-60, round(t*SCALE)+60


def odd(q, low, high, left, right):
    a,b,x,y = (F(v,SCALE) for v in (low,high,left,right))
    h2 = F(1,25)
    need(0 < x < y < F(1,2) < a < b < 1, ("odd domain",q))
    need(pair_ratio(a)**(2*q-1) < q*q < pair_ratio(b)**(2*q-1), ("odd a",q))
    # Cubic signs at the two ends, valid for the entire a bracket.
    need(q*x*(x*x+h2-b*b)+a*(a*a+h2-x*x) > 0, ("cubic left", q))
    need(q*y*(y*y+h2-a*a)+b*(b*b+h2-y*y) < 0, ("cubic right",q))
    # Fourth powers of the raw moduli of two endpoint candidates.
    inner_low = ((x+a)**2+h2)**(q+1)*((a-y)**2+h2)**(q-1)
    inner_high = ((y+b)**2+h2)**(q+1)*((b-x)**2+h2)**(q-1)
    edge_low = ((1+a)**2+h2)**(q+1)*((1-b)**2+h2)**(q-1)
    edge_high = ((1+b)**2+h2)**(q+1)*((1-a)**2+h2)**(q-1)
    if q <= 25:
        need(inner_high < edge_low, ("odd edge",q))
    else:
        need(inner_low > edge_high, ("odd inner",q))
    if q==29:
        need(q**(2*q) > endpoint_ratio(b)**(2*q-1), "all larger odd degrees")
    return {"degree":q, "units":[low,high,left,right],
            "maximum":"endpoint" if q<=25 else "inner"}


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true", help="regenerate the checked data")
    args = ap.parse_args()
    transition()
    if args.write:
        entries = [row(q, *seed(q)) for q in DEGREES]
        odds = [odd(q, *odd_seed(q)) for q in range(3,30,2)]
    else:
        records = json.loads(CASES.read_text())
        need(records["a_scale"] == SCALE, "scale")
        entries = [row(q, *r["a_units"])
                   for q, r in zip(DEGREES, records["rows"], strict=True)]
        odds = [odd(q, *r["units"]) for q, r in
                zip(range(3,30,2), records["odd"], strict=True)]
    data = {"a_scale": SCALE, "rows": entries, "odd":odds}
    print("certified odd-degree cubic comparisons",len(odds),"and monotone tail")
    body = ["% Certified by software/laws.py from cases/laws.json."]
    body.append(r"\newcommand{\lawrows}{%")
    for r in entries:
        line = "{degree} & {endpoint} & {interior} & ${counts}$".format(**r)
        body.append(line + r" \\")
        print(r["degree"], r["endpoint"], r["interior"], r["counts"], r["ratio"])
    body.append("}")
    table = "\n".join(body) + "\n"
    if args.write:
        CASES.write_text(json.dumps(data, indent=2) + "\n")
        TABLE.write_text(table)
    need(json.loads(CASES.read_text()) == data, "case data")
    need(TABLE.read_text() == table, "table")
    # The plotted heights are rounded only for display.
    diagrams = {r["degree"]: r["ratio"] for r in entries if r["degree"] in (128,4096)}
    need(diagrams == {128:"0.687",4096:"0.399"}, "figure heights")
    print("figure heights", diagrams)


if __name__ == "__main__":
    main()

"""Check the fourth trace by assigning signatures to explicit monomials."""
from io import StringIO
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent


def check(ok):
    if not ok:
        raise ValueError("invalid trace proof")


def instructions(z):
    lines = (ROOT / "basis.txt").read_text().splitlines()
    check(int(lines[0]) == 589 and int(lines[590]) == 756)
    check(len(z["eq"]) == 756 and len(z["squares"]) == 110)
    check(all(type(v) is int for v in z["eq"]))
    pool = {}
    for line in lines[1347:]:
        block, r, length, *rest = map(int, line.split())
        check(len(rest) == length*4 and 0 <= r <= 4)
        pool[block] = r, [rest[j:j+4] for j in range(0, len(rest), 4)]
    buf = StringIO()
    for i, line in enumerate(lines[:1347]):
        v = list(map(int, line.split()))
        check(len(v) == (1 if i in (0, 590) else 8 if i < 590 else 7))
        print(*v, file=buf)
    print(len(z["squares"]), file=buf)
    for j, coeff, factor in z["squares"]:
        r, masks = pool[j]
        check(type(factor) is int and factor >= 0 and len(coeff) == len(masks))
        print(r, sum(t != 0 for t in coeff), file=buf)
        for t, m in zip(coeff, masks):
            check(type(t) is int and abs(t) <= 20000)
            if t:
                print(t, *m[4-r:], *m[:4-r], file=buf)
    return buf.getvalue().encode('ascii')


def main():
    z = json.loads((ROOT.parent / 'checks' / 'fourth.json').read_bytes())
    text = instructions(z)
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / 'expand'
        subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O3',
                        '-ftrapv', str(ROOT / 'expand.cpp'), '-o', str(exe)], check=True)
        res = subprocess.run([exe], input=text, stdout=subprocess.PIPE, check=True)
    records = [list(map(int, a.split())) for a in res.stdout.splitlines()]
    check(len(records) == 756 + 110 + 2 and all(len(x) == 589 for x in records))
    check(z["bits"] == 79 and type(z["norm"]) is int)
    scale = 2**79
    weights = [*z['eq'], *(c for j, u, c in z['squares']), z['norm'], scale]
    error = [sum(x*w for x, w in zip(col, weights)) for col in zip(*records)]
    lost = sum(map(abs, error))
    bound = 7**4 * z['norm'] - lost
    check(lost == 2563162127246772345717 and bound == z['lower'] and bound > -61*scale)
    check(sum(abs(u) for u in z['eq']) < 1200000*scale)
    check(0 < -2401*z['norm'] < 61*scale and 200*lost < scale)
    print('trace audit passed', 'loss', lost, 'upper numerator', -bound)


if __name__ == '__main__':
    main()

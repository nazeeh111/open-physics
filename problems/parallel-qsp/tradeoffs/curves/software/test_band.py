"""Independent comparisons against all ordered pairs, including radical data."""
from fractions import Fraction as F
from itertools import product
from random import Random
from band import greater, read, test, evaluate, reject_duplicates
import json


def require(b, data):
    if not b:
        raise ArithmeticError(data)


def positive(u, v, c):
    # sqrt(u)-sqrt(v)>c >= 0. Check sign before squaring the difference.
    return (u > v and u+v-c*c > 0 and
            (u+v-c*c)**2 > 4*u*v)


def direct(rows, slope, D, chosen=None):
    pairs = product(range(len(rows)), repeat=2) if chosen is None else (chosen,)
    for i, j in pairs:
        x, a, _ = rows[i]
        y, b, _ = rows[j]
        if positive(a, b*D**2, slope*abs(x-y)):
            return i, j
    return None


def oversized():
    # Each count fits under the decimal digit limit, but their sum does not.
    from pathlib import Path
    import subprocess
    import sys

    from tempfile import TemporaryDirectory
    s = '9'*640
    record = '{"sites":[[0,' + s + '],[1,' + s + ']]}'
    with TemporaryDirectory() as folder:
        path = Path(folder, 'large.json')
        path.write_text(record, encoding='utf-8')
        run = subprocess.run([sys.executable, '-BSO', '-X', 'int_max_str_digits=640',
                              str(Path(__file__).with_name('band.py')), str(path)],
                             capture_output=True, text=True)
    require(run.returncode == 2 and 'Traceback' not in run.stderr and
            '640' in run.stderr, 'oversized degree')
    print("Oversized degree rejected")


def checks():
    oversized()
    radical = 0
    for a, b, c in product(range(8), range(8), range(-12, 13)):
        u, v, t = F(a*a, 16), F(b*b, 16), F(c, 4)
        require(greater(u, v, t) == (a>b+c), (u, v, t))
        radical += 1
    seed = Random(18943)
    trials = 0
    for n in range(1, 11):
        for j in range(14):
            rows = [(F(seed.randrange(-6, 7), 3),
                     F(seed.randrange(0, 22), 23), 1)
                    for i in range(n)]
            order = sorted(range(n), key=lambda i: rows[i][0])
            for D in (F(1), F(4, 3), F(7)):
                for slope in (F(0), F(1, 4), F(3, 7), F(1)):
                    found = test(rows, order, slope, D)
                    other = direct(rows, slope, D)
                    require((found is None) == (other is None), rows)
                    if found is not None:
                        require(direct(rows, slope, D, found) == found, rows)
                    trials += 1
                result = evaluate(rows, D, 9)
                if result["status"] == "fails_at_one":
                    require(direct(rows, F(1), D), result)
                else:
                    a, b = F(result["lower"]), F(result["upper"])
                    require(b-a <= F(1,512) and direct(rows,b,D) is None, result)
                    if b > 0:
                        require(direct(rows,a,D,result["counterexample_at_lower"]), result)
    print("Radical signs", radical, "ordered-pair comparisons with scans", trials)
    band = [(F(i, 512), F(i*i, 1024**2), 1) for i in range(4096)]
    big = evaluate(band, F(1), 8)
    require(big["status"] == "passes" and F(big["upper"]) == F(1,2), big)
    print("Large sorted list", big)
    for c, state in [(1,"unresolved_at_one"), ("99/100","passes"),
                     ("11/10","fails_at_one")]:
        data = read({"roots": [[0,0],[1,c]]})
        require(evaluate(data,F(1),12)["status"]==state, c)
    bad = [{}, {"coefficients":[1]}, {"roots":[]}, {"quadratics":[[0,-1,2]]},
           {"sites":[[0,True]]}, {"roots":[[0,0.4]]}, {"sites":[[False,1]]},
           {"roots":[[1,0]],"sites":[[1,1]]}, {"quadratics":[[1,0]]}]
    for obj in bad:
        try:
            read(obj)
        except ValueError:
            continue
        raise ArithmeticError(obj)
    try:
        json.loads('{"sites": [], "sites": [[0,1]]}', object_pairs_hook=reject_duplicates)
    except ValueError:
        pass
    else:
        raise ArithmeticError("duplicate key")
    print("Tolerance boundary cases", 3, "malformed inputs rejected", len(bad)+1)


if __name__ == "__main__":
    checks()

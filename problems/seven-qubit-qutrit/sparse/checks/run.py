"""Reconstruct all supports and the remaining companion systems."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import argparse
import os
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import charts
import kernel
from charts import check


def compile_program(folder, name):
    path = Path(folder)/name
    run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O3', '-ftrapv',
         HERE/(name+'.cpp'), '-o', path], check=True)
    return path


def finish_seventeen(supports):
    check(len(supports) == 1, 'size 17 survivor count')
    for S in supports:
        check(len(set(S)) == len(S) == 17 and min(S) >= 0 and max(S) < 128,
              '17-point support')
        a, b = charts.edge(S)
        print('17-point support', list(S), 'edge', a, b, 'mass 1/8')


def arrays(lengths=(16, 17)):
    sets, _ = charts.read_cases()
    with TemporaryDirectory() as temp:
        binary = compile_program(temp, 'arrays')
        canon = compile_program(temp, 'canonical')
        for n in lengths:
            data = run([binary, str(n)], check=True, capture_output=True)
            print('Length', n, data.stderr.decode('ascii').strip(), flush=True)
            counts = {16: (89, 3166, 149805, 256815, 123991, 1779),
                      17: (170, 10997, 1004593, 7334287, 381018, 47)}
            t = data.stderr.split()
            check(tuple(map(int, t[3:8]+t[9:10])) == counts[n], 'primary totals')
            rows = data.stdout.splitlines()
            check(int(data.stderr.split()[-1]) == len(rows), 'support count')
            if n == 16:
                check(len(rows) == 695, 'size 16')
                # Each actual image is tested against explicit orbit representatives.
                table = run([canon], input=data.stdout, check=True, capture_output=True)
                new = [tuple(map(int, s.split())) for s in table.stdout.splitlines()]
                check(new == sets, 'cube isometry classes')
                print('16-point supports covered by 31 classes.', flush=True)
            else:
                finish_seventeen([tuple(map(int, s.split())) for s in rows])
                print('All 17-point supports excluded.', flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--stage', choices=('arrays', 'angles', 'planes', 'all'), default='all')
    stage = parser.parse_args().stage
    if stage in ('arrays', 'all'):
        arrays()
    if stage in ('angles', 'all'):
        charts.main()
    if stage in ('planes', 'all'):
        with TemporaryDirectory() as temp:
            kernel.test(compile_program(temp, 'cubic'))
    print('Primary verification passed for', stage)


if __name__ == '__main__':
    main()

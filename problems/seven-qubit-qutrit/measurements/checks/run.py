"""Reproduce the graph classification and the exact numerical inequalities."""
from pathlib import Path
from runpy import run_path


def read(module):
    return run_path(str(Path(__file__).resolve().with_name(module + '.py')))


if __name__ == '__main__':
    exact = read('bounds')
    for section in ('sidon', 'exceptional', 'arithmetic', 'simplex'):
        exact[section]()
    direct = read('labelled')['count']()
    print('Direct count', direct, flush=True)
    other = read('independent')['count']()
    if direct != other or direct != (1351132, 740320, 5678, 22):
        raise ArithmeticError((direct, other))
    print('Both graph enumerations agree on all four totals.', flush=True)

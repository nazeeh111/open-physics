"""Compile a small C++17 check and enumerate all labelled graphs in memory."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import os


def count():
    with TemporaryDirectory() as d:
        program = Path(d)/'all'
        run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O2',
             str(Path(__file__).resolve().with_name('all.cpp')), '-o', str(program)], check=True)
        result = run([str(program)], text=True, capture_output=True, check=True)
    counts = tuple(map(int, result.stdout.split()))
    if len(counts) != 4 or sum(counts) != 2**21 or counts[3] != 22:
        raise ValueError(counts)
    return counts


if __name__ == '__main__':
    print('Labelled graphs. Dimensions 0, 1, 2, exceptions', count())

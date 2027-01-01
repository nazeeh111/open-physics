"""Spin windows for a ladder in units of its leg exchange.

A number from an eigensolver never becomes a lower bound here. The compiled
kernel checks all rows of an integer comparison matrix. A small independent
implementation of the sector and shift is in tests/test_windows.py.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import comb, lcm
from pathlib import Path
import subprocess

@dataclass(frozen=True)
class Graph:
    colors: list
    edges: list
    fields: list

    def encode(self, name, eps):
        n = len(self.colors)
        if len(self.fields) != n or n % 2 or n > 24:
            raise ValueError("invalid sector")
        vals = [w for _, _, w in self.edges] + self.fields
        unit = lcm(10_000_000, *(x.denominator for x in vals))
        # Use no more common factors than necessary on larger denominators.
        if unit > 2_000_000_000:
            unit = lcm(*(x.denominator for x in vals))
        def scale(x):
            v = x*unit
            if v.denominator != 1:
                raise ArithmeticError('nonintegral coupling')
            return int(v)
        lines = [f"{name} {n} {len(self.edges)} {unit} {eps}",
                 ' '.join(map(str, self.colors))]
        lines.extend(f"{i} {j} {scale(w)}" for i, j, w in self.edges)
        lines.append(' '.join(str(scale(x)) for x in self.fields))
        return '\n'.join(lines)+'\n', unit

    def energy(self, unit, cap):
        # Largest eigenvalue of K is <= cap. All terms are rational.
        c = sum(w for _, _, w in self.edges)*Q(1,4) + sum(map(abs, self.fields))*Q(1,2)
        return c - Q(cap, 2*unit)


def make_graph(which, r, x):
    """All exchanges are rational and positive, so the Marshall sign rule applies."""
    if which == "chain":
        m = 14
        colors = [(-1)**i for i in range(m)]
        return Graph(colors, [(i, (i+1)%m, Q(1,m)) for i in range(m)],
                     [r*x*a/m for a in colors])
    if which == "pair":
        return Graph([1,-1,-1,1], [(0,2,Q(1)),(1,3,Q(1)),(0,1,r),(2,3,r)],
                     [x,-x,-x,x])
    if which != "tile":
        raise ValueError("unknown graph")
    colors = [(-1)**(i+j) for i in range(8) for j in (0, 1)]
    edges = [(i, i+2, Q(1)) for i in range(14)]
    edges += [(i, i+1, r) for i in range(0,16,2)]
    return Graph(colors, edges, [x, -x]+[Q(0)]*12+[-x, x])


def jobs(r):
    """Quadratic interpolation correction included for every grid point."""
    for which, step, coeff in (("tile", 16, Q(2)), ("chain", 24, r/2), ("pair", 64, Q(2))):
        for i in range(step//2+1):
            x = Q(i, step)
            yield (f"{which}-{i}", make_graph(which, r, x),
                   coeff*(x*x-Q(1, 4*step**2)), 1e-6 if which=="pair" else 1e-5)


def prove_zero_sector(kernel, items, verbose=False):
    """Bound only the zero-magnetization sector. A reflection is needed for global use."""
    entries = {}
    for key, g, extra, tol in items:
        if key in entries:
            raise ValueError("duplicate window")
        payload, unit = g.encode(key, tol)
        proc = subprocess.run([str(Path(kernel).resolve())], input=payload, text=True,
                              check=True, capture_output=True)
        tag, size, iterations, cap = proc.stdout.split()
        n = len(g.colors)
        if tag != key or int(size) != comb(n, n//2) or int(cap) < 0:
            raise ArithmeticError("incomplete sector")
        e = g.energy(unit, int(cap)) + extra
        entries[key] = e
        if verbose:
            print(key, size, iterations, float(e), flush=True)
    return entries


def small_constants(kernel, r, verbose=False):
    entries = prove_zero_sector(kernel, jobs(r), verbose)
    return {key:min(v for k,v in entries.items() if k.startswith(key+"-"))/div
            for key,div in (("tile",16),("chain",1),("pair",1))}


def ring_lower(kernel, length, ratios, verbose=False):
    """Check sector coverage and convert integer upper Perron bounds to energies."""
    args = [str(Path(kernel).resolve()), str(length)]
    for r in ratios:
        args.extend([str(r.denominator),str(r.numerator)])
    out = subprocess.run(args, text=True, capture_output=True, check=True)
    results = []
    for row, ratio in zip(out.stdout.splitlines(), ratios, strict=True):
        n,j,r,basis,reps,it,cap = map(int, row.split())
        if (n != length or Q(r,j) != ratio or basis != comb(2*n,n)
                or not 0 < reps <= basis or min(it, cap) < 0):
            raise ArithmeticError("invalid periodic comparison")
        value = (Q((2*j+r)*n, 4)-Q(cap, 2**21))/(2*n*j)
        if verbose:
            print("periodic", n, ratio, basis, reps, it, cap, float(value), flush=True)
        results.append(value)
    return results

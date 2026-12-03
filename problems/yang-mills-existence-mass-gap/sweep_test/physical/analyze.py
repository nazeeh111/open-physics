"""Analyze the fresh raw directory or the published physical-time raw.zip."""
import csv
from io import StringIO
from math import fsum, isfinite, sqrt
from pathlib import Path
from statistics import stdev
import sys
from zipfile import ZipFile

from run import CASES


def chain(source, case, j):
    side,beta = CASES[case]
    name = f"L{side}-b{beta}-{j}.csv"
    if isinstance(source,ZipFile):
        data = source.read(name).decode()
    else:
        data = (source/name).read_text()
    values = []
    for i,r in enumerate(csv.DictReader(StringIO(data)),1):
        got = (int(r["L"]),float(r["beta"]),int(r["seed"]),r["start"],int(r["sweep"]))
        want = (side,beta,69100000+1000*case+j,("hot","cold")[j%2],(32 if beta==0 else 1000)+2*i)
        if got != want:
            raise ValueError(f"{name}: wrong chain metadata or sweep: {got}")
        f = [float(r[f"F{t}"]) for t in range(side)]
        trace = float(r["trace"])
        if not all(isfinite(v) for v in [*f,trace]):
            raise ValueError(f"{name}: nonfinite observable")
        c = [fsum(f[t]*f[(t+n)%side] for t in range(side))/side for n in range(side//2+1)]
        values.append([*c,trace])
    if len(values)!=4096:
        raise ValueError(f"{name}: expected 4096 saved configurations")
    return values


def sums(rows):
    return [fsum(col) for col in zip(*rows)]


def statistics(total, nrows):
    *c,trace = (value/nrows for value in total)
    out = {("plaquette_trace",0):trace}
    for n,cn in enumerate(c):
        out["C",n] = cn
        out["C_over_C0",n] = cn/c[0]
        if n < len(c)-1:
            # C(L/2+1)=C(L/2-1); retain the sign of the two reflected differences.
            last = c[n+2] if n+2 < len(c) else c[n]
            out["second_difference_over_C0",n] = (cn-2*c[n+1]+last)/c[0]
        if n:
            right = c[n+1] if n+1<len(c) else c[n-1]
            minor = c[n-1]*right-cn**2
            out["minor",n] = minor
            out["minor_over_C0_squared",n] = minor/c[0]**2
    return out


def block_errors(chains, block_size, total):
    blocks = [sums(rows[i:i+block_size]) for rows in chains for i in range(0,len(rows),block_size)]
    nblocks = len(blocks)
    remaining = sum(map(len,chains))-block_size
    deleted = [statistics([x-b for x,b in zip(total,block)],remaining) for block in blocks]
    return {k:stdev(d[k] for d in deleted)*(nblocks-1)/sqrt(nblocks) for k in deleted[0]}


def analyze(source):
    out = csv.writer(sys.stdout,lineterminator="\n")
    out.writerow(["L","beta","configs","statistic","time_lag","estimate","SE64","SE256",
                  "SE512","SEchains","hot","cold","hot0","cold1","hot2","cold3"])
    for case,(side,beta) in enumerate(CASES):
        chains = [chain(source,case,j) for j in range(4)]
        individual = [sums(c) for c in chains]
        total = sums(individual)
        all_stats = statistics(total,16384)
        errors = [block_errors(chains,b,total) for b in (64,256,512,4096)]
        starts = [statistics(sums(individual[j::2]),8192) for j in (0,1)]
        replicas = [statistics(x,4096) for x in individual]
        for (key,n),estimate in all_stats.items():
            nums = [estimate, *(x[key,n] for x in [*errors,*starts,*replicas])]
            out.writerow([side,beta,16384,key,n,*(f"{x:.10g}" for x in nums)])


if __name__=="__main__":
    path = Path(sys.argv[1])
    if path.is_dir():
        analyze(path)
    else:
        with ZipFile(path) as archive:
            analyze(archive)

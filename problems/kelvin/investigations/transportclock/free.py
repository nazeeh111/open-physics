"""Numerator of the spatially deformed comparison."""
from pathlib import Path
import verify as v

if not __debug__:
    raise RuntimeError("Assertions are needed")


def table():
    a=[[int(x) for x in row.split()] for row in (Path(__file__).parent/"free.txt").read_text().splitlines()]
    assert len(a)==v.n and all(len(row)==v.n and min(row)>0 and sum(row)==v.scale for row in a)
    return a


if __name__=="__main__":
    a=table()
    print("Range of scaled column sums",min(map(sum,zip(*a))),max(map(sum,zip(*a))),flush=True)
    v.NR=440
    v.NT=220
    assert v.compute(a,"numerator before radial cost")>=5305131527638


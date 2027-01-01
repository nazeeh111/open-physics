#!/usr/bin/env python3
"""Certify signed coefficients in an affine chord coordinate without weld sizes."""
import argparse
from contextlib import contextmanager
from pathlib import Path
from tempfile import mkstemp
from subprocess import run
import os
import sys

HERE=Path(__file__).resolve().parent
BASE=HERE.parents[1]
SCRATCH=BASE/".scratch"/"interior"
sys.path.insert(0,str(HERE.parent/"robin"))
import check

def payload():
    # Only the coefficient targets are passed to the numeric checker.
    src=check.stream(check.REF/check.RAW,check.REF/check.LTPS).splitlines()
    goals=src[-128:]
    assert all(len(x.split())==8 for x in goals)
    return "\n".join(src[:-128]+[" ".join(x.split()[:4]) for x in goals])+"\n"

@contextmanager
def program(name):
    SCRATCH.mkdir(parents=True,exist_ok=True)
    fd,filename=mkstemp(prefix=name+"-",dir=SCRATCH)
    try:
        os.close(fd)
        run(["c++","-std=c++17","-O2","-Wall","-Wextra",str(HERE/(name+".cpp")),"-o",filename],check=True)
        yield filename
    finally:
        Path(filename).unlink(missing_ok=True)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--family",choices=["12","24","48"])
    p.add_argument("--trace",action="store_true")
    a=p.parse_args()
    with program("chord") as exe:
        run([exe,a.family or "0",str(int(a.trace))],input=payload(),text=True,check=True)

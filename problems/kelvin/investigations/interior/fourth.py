#!/usr/bin/env python3
"""Bound the second derivative of the edge Hessian from the raw graphs."""
from argparse import ArgumentParser
from pathlib import Path
from subprocess import run
from tempfile import mkstemp
import os
import chord

if not __debug__:
    raise RuntimeError("assertions required")
HERE=Path(__file__).resolve().parent

def verify(family,control):
    definitions,main=(HERE/"chord.cpp").read_text().split("int main(int argc,char**argv){")
    assert main.strip().endswith("}")
    code=definitions+"\n"
    if control:
        code+="#define FOURTH_DIAGNOSTICS\n"
    code+=(HERE/"fourth.cpp").read_text()
    if control:
        # The existing Point class independently evaluates the corrected
        # Hessian at a sample using second derivatives only.
        prefix,rest=(HERE/"gauge.cpp").read_text().split("struct Continue {")
        assert rest.strip().endswith("}")
        code+="\n"+prefix+"\n}\n"+(HERE/"differences.cpp").read_text()
    chord.SCRATCH.mkdir(parents=True,exist_ok=True)
    fd,name=mkstemp(prefix="fourth-",dir=chord.SCRATCH)
    try:
        os.close(fd)
        run(["c++","-I",str(HERE),"-std=c++17","-O2","-Wall","-Wextra","-x","c++","-","-o",name],
            input=code,text=True,check=True)
        run([name,family],input=chord.payload(),text=True,check=True)
    finally:
        Path(name).unlink(missing_ok=True)

if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    a=p.add_mutually_exclusive_group()
    a.add_argument("--family",choices=["8","12","24","48"],default="0")
    a.add_argument("--control",action="store_true",help="compare signed entries with centered differences only")
    args=p.parse_args()
    verify(args.family,args.control)

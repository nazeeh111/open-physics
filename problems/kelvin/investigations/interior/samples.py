#!/usr/bin/env python3
"""Recompute and verify endpoint samples for the curvature-metric estimate."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import mkstemp
import os
import sys
import chord

HERE=Path(__file__).resolve().parent
DATA=HERE/"samples.txt"

def collect():
    # Keep the one implementation of all geometry operations. The new
    # translation unit has its own main for the second parameter grid.
    src=(HERE/"chord.cpp").read_text()
    head,tail=src.split("int main(int argc,char**argv){")
    assert tail.strip().endswith("}")
    code=head+"\n"+(HERE/"samples.cpp").read_text()
    chord.SCRATCH.mkdir(parents=True,exist_ok=True)
    fd,name=mkstemp(prefix="edge-samples-",dir=chord.SCRATCH)
    try:
        os.close(fd)
        run(["c++","-I",str(HERE),"-std=c++17","-O2","-Wall","-Wextra","-x","c++","-","-o",name],
            input=code,text=True,check=True)
        return run([name],input=chord.payload().encode(),stdout=-1,check=True).stdout
    finally:
        Path(name).unlink(missing_ok=True)

if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("--print",action="store_true",help="write the verified endpoint table to stdout")
    a=p.parse_args()
    data=collect()
    if a.print:
        sys.stdout.buffer.write(data)
    else:
        assert data==DATA.read_bytes()
        print(len(data.splitlines()),"sample rows agree, SHA256",sha256(data).hexdigest())

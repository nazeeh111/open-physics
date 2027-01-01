#!/usr/bin/env python3
"""Check the regular-edge Hessian ceilings by continuation from the singular ends."""
from pathlib import Path
from subprocess import run
from tempfile import mkstemp
import os
import chord

HERE=Path(__file__).resolve().parent

def verify():
    definitions,main=(HERE/"chord.cpp").read_text().split("int main(int argc,char**argv){")
    assert main.strip().endswith("}")
    code=definitions+"\n"+(HERE/"hessian.cpp").read_text()
    chord.SCRATCH.mkdir(parents=True,exist_ok=True)
    fd,name=mkstemp(prefix="hessian-",dir=chord.SCRATCH)
    try:
        os.close(fd)
        run(["c++","-I",str(HERE),"-std=c++17","-O2","-Wall","-Wextra","-x","c++","-","-o",name],
            input=code,text=True,check=True)
        run([name],input=chord.payload(),text=True,check=True)
    finally:
        Path(name).unlink(missing_ok=True)

if __name__=="__main__":
    verify()

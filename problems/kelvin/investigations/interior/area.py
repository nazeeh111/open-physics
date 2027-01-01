#!/usr/bin/env python3
"""Certify rounded face areas from boundary conormal integrals and the CMC identity."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path
from subprocess import run
from tempfile import mkstemp
import os

import chord
from check import pinned, REF, RAW
from modes import dyadic

if not __debug__:
    raise RuntimeError("assertions required")
HERE=Path(__file__).resolve().parent
TARGETS=((Q(".438010"),Q(".438015")),(Q(".305220"),Q(".305230")),
         (Q(".552580"),Q(".552594")))

def collect():
    # Append a second quadrature driver to the shared geometric definitions.
    definitions,main=(HERE/"chord.cpp").read_text().split("int main(int argc,char**argv){")
    assert main.strip().endswith("}")
    code=definitions+"\n"+(HERE/"area.cpp").read_text()
    chord.SCRATCH.mkdir(parents=True,exist_ok=True)
    fd,name=mkstemp(prefix="area-",dir=chord.SCRATCH)
    try:
        os.close(fd)
        run(["c++","-I",str(HERE),"-std=c++17","-O2","-Wall","-Wextra","-x","c++","-","-o",name],
            input=code,text=True,check=True)
        return run([name],input=chord.payload(),text=True,stdout=-1,check=True).stdout
    finally:
        Path(name).unlink(missing_ok=True)

def interval(a,b):
    assert 0<a<b
    return f"[{a*10**12//1}, {-(-b*10**12//1)}] times 1e-12"

def proof(data):
    rows={}
    for line in data.splitlines():
        f,j,k,x,y=map(int,line.split())
        assert 0<x<y and (f,j) not in rows
        rows[f,j]=(k,Q(x,10**12),Q(y,10**12))
    assert {key:v[0] for key,v in rows.items()}=={
        (12,0):0,(12,1):2,(24,0):1,(24,1):2,(48,0):0,(48,1):0,(48,2):1}
    jet=list(map(dyadic,pinned(REF/RAW)["jet_qd4_hex"]))
    a,b,s,om,phi,p=jet[:6]
    assert a*a+b*b<Q(".71")**2 and 3*s*s<Q(".71")**2
    assert Q(".292")<b<Q(".293") and Q(".639")<a<Q(".640")
    assert Q(".483")**2<s*s+(s-b)**2+(s-a)**2
    assert (Q("1.5")-a-b)**2>3*Q(".327")**2
    assert Q(".483")*(1-Q(".05")**2/2)/Q("1.02")>Q(".47")
    assert Q(".16")<p<Q(".17")
    assert Q(".71")+Q(".30")<Q("1.1") and Q(".71")+Q(".51")/2<Q("1.1")
    r=Q("4.502612e-8")
    delta,e=Q("7e-8"),Q("9e-8")
    assert Q("1.483980")*r<delta and Q("1.815734")*r<e
    # Corresponding center/solution normals differ by at most e/(1-e)
    # along the straight material homotopy. The flat normal is fixed.
    j=Q("9.73e-7")
    assert 2*e+e*e<j
    # Radial extension on the flat hexagon (geometry/README.md).
    flat=(Q('1.483980')+Q('.55')*Q('1.815734'))*r/Q('.23')
    assert flat>e and 2*flat+flat*flat<j
    radii=[Q("1.1"),Q("1.1"),Q("1.1")]
    arcs=[Q(".30")+2*Q(".51"),2*Q(".51"),Q(".30")+Q(".51")]
    for i in range(3):
        L,U=[sum(v[k] for v in rows.values() if v[0]==i) for k in (1,2)]
        shift=(delta*(1+e)+radii[i]*(e+(0 if i==2 else e/(1-e))))*arcs[i]
        L-=shift
        U+=shift
        if i==0:
            # Twelve congruent F1 interfaces on the unit-volume chamber.
            L+=(p-r)/8
            U+=(p+r)/8
            assert U-p/4<TARGETS[0][0]
        if i==2:
            L*=2;U*=2
        lo,hi=TARGETS[i]
        print(f"F{i+1} solution",interval(L,U),"center",interval(L/(1+j),U/(1-j)),flush=True)
        assert lo<L/(1+j)<=L<=U<=U/(1-j)<hi
    print("Rounded area intervals hold on the solution and the corrected center.")

if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--control",action="store_true",help="replay only the recorded integral bounds")
    args=parser.parse_args()
    if args.control:
        data=(HERE/"integrals.txt").read_text()
    else:
        data=collect()
    print("Integral bounds at scale 1e-12 (family, arm, receiving graph, lower, upper)",flush=True)
    print(data,end="",flush=True)
    proof(data)
    if not args.control:
        assert data==(HERE/"integrals.txt").read_text()

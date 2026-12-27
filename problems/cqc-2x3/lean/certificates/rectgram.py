"""Construct the full integer Gram proofs for the rectangle catalogue.

One reduced positive matrix and one congruence per block. Localizing
matrices admit a common exact divisor and we put it back in the weight.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import sys

from packgram import prepare, lean, require, SCALE
from liftgram import transform, transformed, matrix
from grams import read_file

DIV = 5**10
NAMES = [f"{k}{i:02}" for k,n in [("B",44),("T",9),("U",24)] for i in range(1,n+1)]
PREFACE = """import CQC.GramLift

set_option maxRecDepth 32000
set_option maxHeartbeats 72000000
"""


def load(path):
    z = read_file(path)
    require(z["id"] == path.stem and z["id"] in NAMES, "wrong identifier")
    b = z["id"][0] == "B"
    require(len(z["forms"])==(10 if b else 7), "form count")
    for key in ("den","common"):
        require(type(z[key]) is int and z[key]>0,key)
    require(z["common"]==10**13, "coefficient denominator")
    require(len(z["bounds"])==(3 if b else 1) and
            all(type(x) is int and 0<=x<10**8 for x in z["bounds"]), "bounds")
    require(len(z["scales"])==3 and all(type(x) is int and x>0 for x in z["scales"]),"scales")
    require(len(z["coefficients"])==(29 if b else 23) and
            all(type(x) is int for x in z["coefficients"]),"coefficients")
    require(len(z["center"])==(362 if b else 264) and
            all(type(x) is int for x in z["center"]),"centering")
    return z


def full(data, i):
    S, H=data["forms"][i]
    n = 90 if i>=4 else 135 if data["id"][0]=="B" else 105
    d = DIV if i>=4 else 1
    require(all(type(v) is int and v%d==0 for row in H for v in row), "divisibility")
    T=[[v//d for v in row] for row in H]
    K=transform(matrix(T),S,n)
    bits=max(abs(x) for row in K for x in row).bit_length()
    require(bits<=(96 if i>=4 else 120), "reduction width")
    return S,T,K,bits


def generate(dest, data):
    name = data["id"]
    blocks=[PREFACE]
    for i in range(len(data["forms"])):
        S,T,K,bits=full(data,i)
        rows,cols,pivot,rr=prepare((S,T))
        ns="Gram"+name+"Block"+str(i)
        blocks.append(lean(rows,cols,ns))
        blocks.append(transformed(ns,S,K,SCALE))
        print(name,i,len(S),len(K),bits,rr.bit_length(),flush=True)
    src="\n".join(blocks)
    file=dest/"CQC"/("RectGram"+name+".lean")
    file.write_text(src)
    print(sha256(src.encode()).hexdigest(),file.name,flush=True)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("grams",type=Path)
    p.add_argument("dest",type=Path)
    p.add_argument("names",nargs="*")
    a=p.parse_args()
    (a.dest/"CQC").mkdir(exist_ok=True,parents=True)
    names=a.names or NAMES
    require(len(names)==len(set(names)) and set(names)<=set(NAMES), "names")
    for name in names:
        generate(a.dest,load(a.grams/(name+".gz")))


if __name__=="__main__":
    main()

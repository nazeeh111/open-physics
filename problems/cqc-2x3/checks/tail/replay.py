"""Reproduce the integer bounds with Python 3.10+ and a C++17 compiler."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import os
import subprocess
import sys

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("--audit-all",action="store_true",
                    help="use the independent Python audit for all 358103 matrices")
opts=parser.parse_args()
base=Path(__file__).resolve().parent
expected={"spectral.cpp","nodes.py","examples.py","audit.py","replay.py"}
seen=set()
for line in (base/"inputs.sha256").read_text(encoding="ascii").splitlines():
    digest,name=line.split()
    if name in seen or name not in expected:
        raise ValueError("unexpected or duplicate input")
    seen.add(name)
    if digest!=sha256((base/name).read_bytes()).hexdigest():
        raise ValueError("checksum mismatch on "+name)
if seen!=expected:
    raise ValueError("incomplete manifest")

sys.path.insert(0,str(base))
import audit
import nodes

# Row number, number of matrices, number of subdivisions, depth and
# maximum integer upper bound among accepted nodes.
expected_rows=[
    [0,25423,9659,27,7109000],
    [1,37450,6515,24,7135200],
    [2,40274,14032,23,7110300],
    [3,24600,90,5,7490900],
    [4,16630,2210,14,7125000],
    [5,12210,0,0,7416600],
    [6,12210,0,0,8196300],
    [7,48840,0,0,7584900],
    [8,48840,0,0,7834200],
    [9,12324,57,7,7232300],
    [10,26926,1253,14,7203000],
    [11,21630,4710,17,7116000],
    [12,13204,497,10,7176000],
    [13,17542,2721,15,7105500]
]

nodes.boxes()
subprocess.run([sys.executable,"-IB",str(base/"examples.py")],check=True)
text="".join(" ".join(map(str,row))+"\n" for row in nodes.inputs())
with TemporaryDirectory() as d:
    exe=Path(d)/"spectral"
    cmd=[os.environ.get("CXX","c++"),"-std=c++17","-O3","-ftrapv",
         "-Wall","-Wextra",str(base/"spectral.cpp"),"-o",str(exe)]
    subprocess.run(cmd,cwd=d,check=True)
    print("Checking the Hermitian matrices.",flush=True)
    options=["--audit-all"] if opts.audit_all else []
    p=subprocess.run([str(exe)]+options,input=text,cwd=d,check=True,text=True,
                     stdout=subprocess.PIPE)
lines=p.stdout.splitlines()
if not lines or lines[-1]!="All spectral covers passed.":
    raise ValueError("spectral check incomplete")
reports=[list(map(int,s.split()[1:])) for s in lines if s.startswith("cover ")]
if reports!=expected_rows:
    raise ValueError("unexpected spectral statistics")
for r in reports:print("cover",*r)
print(sum(r[1] for r in reports),"matrices checked.",flush=True)
counts=audit.check(lines)
if opts.audit_all and counts!=[r[1] for r in reports]:
    raise ValueError("incomplete independent check")
print("All exact checks passed.",flush=True)

"""Recheck or build the two lists of certified spectral windows."""
from argparse import ArgumentParser
from csv import DictWriter
from fractions import Fraction as Q
from io import StringIO
from math import ceil, comb, isqrt, prod
from pathlib import Path

from probe_check import inventory, need, price, read, verify
from probe_error import bias, tail
from probe_filters import CENTER, SIZES, encode, geometry, input_for


def decimal(v,places=10,up=False,root=False):
    scale = 10**places
    y = v*scale**(2 if root else 1)
    a = y.numerator//y.denominator
    if root:
        a = isqrt(a)
    if up and (a*a if root else a)!=y:
        a += 1
    return str(a//scale)+"."+str(a%scale).zfill(places)


def cost(A):
    return ceil(73780*A*A)


def study(folder, m, moved=False, build=False):
    tag = ("move-" if moved else "peak-")+str(m)
    src = folder/(tag+".json")
    cert = folder/(tag+".proof.json")
    if build:
        folder.mkdir(parents=True,exist_ok=True)
        if not src.exists():
            with src.open("xb") as out:
                out.write(encode(input_for(m,moved)))
    doc = read(src)
    need(doc==input_for(m,moved),"input drift")
    if build:
        from probe_split import publish
        publish(doc,cert,(-CENTER,CENTER),4,5,resume=cert.exists())
    proof = read(cert)
    result = verify(doc,proof)
    table = inventory(doc)
    n = [t[2] for t in table]
    need(proof["points"]==["-3/4","3/4"] and proof["method"]==
         ("remainders" if moved else "product"),"method and probes")
    c = [1/(4*(1-u*u)) for u in geometry(m,moved)]
    gamma = sum(Q(9,16)-v for v in c)
    end = price(table,n,Q(1))/price(table,n,CENTER)
    z = 1/CENTER**2-1
    need(end==prod(1+z+v*z*z for v in c)*(1-z/8)**(8*m),"window normalization")
    lo,hi,w,calls = bias(c)
    need(0<=lo<=hi<=1 and hi-lo<=Q(1,10**7),"bias bracket")
    K2 = result["squared"]
    # The signed word dictionary charges all coefficients. The mixed
    # comparator uses a serial prefix and represents the entire tail.
    mixed = 1+22*tail(m)
    words = 2-end
    need(1<mixed<K2<words<=2,"resource ordering")
    return dict(tag=tag,degree=20*m,cap=5*m,unordered_rows=comb(10*m,5*m)//2,
                K_lo=decimal(K2,root=True),K_hi=decimal(K2,up=True,root=True),
                K2_lo=decimal(K2,12),K2_hi=decimal(K2,12,up=True),
                gamma_lo=decimal(gamma,8),gamma_hi=decimal(gamma,8,up=True),
                bias_lo=decimal(lo,8),bias_hi=decimal(hi,8,up=True),
                witness_z=str(w),evaluations=calls,endpoint_hi=decimal(end,12,up=True),
                direct=cost(K2),words_at_least=cost(words),mixed_at_most=cost(mixed),
                leaves_at_least=2*(m//6)+2,bytes=cert.stat().st_size,
                pieces=result["intervals"],cover_degree=result["degree_in_cover"])


def table(dest, records, build):
    out = StringIO()
    writer = DictWriter(out,fieldnames=list(records[0]),lineterminator="\n")
    writer.writeheader()
    writer.writerows(records)
    data = out.getvalue().encode("ascii")
    if build and not dest.exists():
        with dest.open("xb") as f:
            f.write(data)
    need(dest.read_bytes()==data,"result table mismatch")


def run(root,build):
    rows = []
    for m in SIZES:
        for moved in (False,True):
            row = study(root/"examples",m,moved,build)
            rows.append(row)
            print(row["tag"],row["K_lo"],row["bias_hi"],row["direct"],
                  row["words_at_least"],row["mixed_at_most"],flush=True)
    table(root/"windows.csv",rows,build)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("folder",type=Path)
    parser.add_argument("--build",action="store_true")
    a = parser.parse_args()
    run(a.folder,a.build)

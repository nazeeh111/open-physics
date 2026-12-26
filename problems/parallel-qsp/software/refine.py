#!/usr/bin/env python3
"""Resolve close-to-one cases using a stricter cutoff or an even composition."""
import argparse
import csv
import io
from fractions import Fraction as Q
from pathlib import Path

from bench import key
from charges import at_left, halve
from join import load_job, search, start
from join_check import verify
from replay import interval
from reserve_batch import instance
from verify import certify_layers, read, require

CASES=(("gauss",22,2,4),("entropy",24,2,0),("entropy",28,2,0))


def tighter(folder,case,build):
    p,_=instance(case)
    if case==CASES[-1]:
        # R(x)=S(2x^2-1). Both reduced factors achieve their maxima at -1.
        f=folder/"halved"/(key(case)+".json")
        q=halve(p)
        proof=read(f)
        verify(proof,q,complete=True)
        core=proof["core"]
        B,z=certify_layers(q,core["roots"])
        require(all(at_left(B,z,g) for g in core["job"]["best"]["bins"]),
                "composition endpoint test")
        return dict(case=key(case),method="composition",cuts=len(proof["points"]),
                    K2_lo="1",K2_hi="1")
    f=folder/"refined"/(key(case)+".json")
    if build:
        f.parent.mkdir(exist_ok=True)
        if f.exists():
            doc,data=load_job(f,p)
        else:
            doc,data=start(p,bits=160,accuracy=62,gap=48,sample=1024)
        if verify(doc,p)["status"]=="partial":
            search(doc,data,f)
    proof=read(f)
    result=verify(proof,p,complete=True,winner=True)
    row=dict(case=key(case),method="tighter cutoff",cuts=result["cuts"])
    interval(row,"K2",result["optimal_squared"])
    return row


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("folder",type=Path)
    ap.add_argument("--build",action="store_true")
    args=ap.parse_args()
    rows=[]
    for c in CASES:
        print("begin",key(c),flush=True)
        row=tighter(args.folder,c,args.build)
        rows.append(row)
        print("checked",row,flush=True)
    buf=io.StringIO()
    w=csv.DictWriter(buf,list(rows[0]),lineterminator="\n")
    w.writeheader()
    w.writerows(rows)
    dest=args.folder/"refined.csv"
    if args.build:
        dest.write_bytes(buf.getvalue().encode())
    require(dest.read_bytes()==buf.getvalue().encode(),"stale refined table")


if __name__=="__main__":
    main()

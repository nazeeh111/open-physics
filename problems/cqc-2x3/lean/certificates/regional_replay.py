"""Build the joint cap and small-square implication using only new output files."""
from pathlib import Path
import argparse
import os
import shutil
from cap_replay import scripts,check,run,HERE,require
import square_replay


def connect(dest,folder,names,terminal):
    result=[]
    for name in [*names,terminal]:
        root=HERE if name==terminal else folder
        src=root/"CQC"/(name+'.lean')
        out=dest/"CQC"/src.name
        require(not out.exists(),'duplicate module '+name)
        if root==HERE:
            shutil.copyfile(src,out)
        else:
            try:
                os.link(src,out)
            except OSError:
                shutil.copyfile(src,out)
        result.append(name)
    return result


def specials(dest):
    (dest/"CQC").mkdir()
    cap=dest/"cap"
    scripts(cap)
    order=connect(dest,cap,check(cap,"cap"),"CapProved")
    square=dest/"square"
    square.mkdir()
    square_replay.generate(square)
    order+=connect(dest,square,check(square,"square"),"SquareProved")
    order+=connect(dest,HERE,[],"ClosedCapProved")
    order+=connect(dest,HERE,[],"ClosedSmallProved")
    require(len(order)==259,'number of dependencies')
    return order


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory",type=Path)
    p.add_argument("--generate-only",action="store_true")
    args=p.parse_args()
    dest=args.directory.resolve()
    dest.mkdir(exist_ok=False,parents=True)
    modules=specials(dest)
    if not args.generate_only:
        run(dest,modules,"SpecialRegions")


if __name__=="__main__":
    main()

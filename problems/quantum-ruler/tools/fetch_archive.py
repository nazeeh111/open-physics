"""Fetch hash-pinned experimental measurements. Never run upstream code."""
import argparse
from hashlib import sha256
from pathlib import Path
from subprocess import check_output
from quantum_ruler.catalog import C
from quantum_ruler.echo import OBS
from quantum_ruler.copper_series import CAPS,check_notebook


def _fetch(dest,url,commit,folder,hashes):
    dest.mkdir(parents=True,exist_ok=True)
    for name,digest in hashes.items():
        target=dest/name
        if target.exists():
            if sha256(target.read_bytes()).hexdigest()!=digest:
                raise ValueError(f"preserving existing, nonmatching file {target}")
            print("Already verified",name)
            continue
        repo=dest/"source"
        if not repo.exists():
            check_output(["git","clone","--no-checkout",url,str(repo)])
        blob=check_output(["git","-C",str(repo),"show",commit+":"+folder+"/"+name])
        if sha256(blob).hexdigest()!=digest:
            raise ValueError(f"mismatched source for {name}")
        with target.open("xb") as f:
            f.write(blob)
        print("Verified",name,digest)


def fetch(dest):
    _fetch(dest,C["tutorial_git"],C["commit"],"CopperNitrate_dimer",C["data_sha256"])


def fetch_notebook(dest):
    _fetch(dest,C["tutorial_git"],C["commit"],"CopperNitrate_dimer",
           {CAPS["notebook"]:CAPS["notebook_sha256"]})
    print("Verified notebook text",check_notebook((dest/CAPS["notebook"]).read_bytes()))


def fetch_echo(dest):
    _fetch(dest,OBS["repository"],OBS["revision"],OBS["subdirectory"],
           {OBS["readout"]:OBS["sha256"]})


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory",type=Path,nargs="?",default=Path(".cache/copper"))
    parser.add_argument("--penn",type=Path,default=Path(".cache/penn"))
    parser.add_argument("--only",choices=("copper","echo","both","notebook"),default="both")
    args=parser.parse_args()
    if args.only in ("copper","both"):
        fetch(args.directory)
    if args.only=="notebook":
        fetch_notebook(args.directory)
    if args.only in ("echo","both"):
        fetch_echo(args.penn)

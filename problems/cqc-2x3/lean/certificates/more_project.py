"""Extend the 1,049-row result using immutable job manifests.

The dynamic input to Lean is always source or authenticated compiled
modules. A receipt by itself can establish no measurement inequality.
A complete reconstruction requires no CI network or job history.
"""
from pathlib import Path
import argparse
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import added_jobs as receipts
import expanded_project as project
from record_replay import require

SUBDIR=HERE/"additional"


def select(folder=SUBDIR):
    project.FOLDER=folder
    project.PAIR="MoreRows"
    project.NS=project.base.ledger.NS+".MoreRows"
    project.FINAL="MoreRelease"
    project.PRODUCT="more_product"


def collect(*,rows=None,storage=None):
    data=receipts.baseline()
    previous=set(data["earlier"])|set(data["pairs"])
    wanted=receipts.merge(data,receipts.records(project.FOLDER/"jobs"),rows)
    require(previous < set(data["earlier"])|set(data["pairs"]),"no new pairs")
    return receipts.restore(data,wanted,rows=rows,storage=storage)


def prepare(dest):
    base=project.base
    base.regional_sources.prepare(dest)
    base.regional_sources.report(dest)
    base.rebuild_rows.check(dest,receipts.baseline())
    rows=project.k.archive(dest)
    data=collect(rows=rows)
    packet,data,add,files,caches=project.selected(data)
    project.write_source(dest,packet,data,files)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--prepare",type=Path)
    mode.add_argument("--join",nargs=2,metavar=("TEMP","LIBRARY_DIGEST"))
    mode.add_argument("--check",action="store_true")
    args=parser.parse_args()
    select()
    if args.prepare:
        prepare(args.prepare.resolve())
    elif args.join:
        path=Path(args.join[0]).resolve()
        project.join(path,args.join[1],collect(storage=path/"cached"))
    else:
        with tempfile.TemporaryDirectory(prefix="cqc-sources-") as name:
            location=Path(name)
            project.k.run_table.generate(location)
            rows=project.k.archive(location)
            packet,data,add,files,caches=project.selected(collect(rows=rows))
            require(project.parameters(rows,packet["ids"])==
                    {k:v for k,v in packet.items() if k!="sources"},"geometric claims")
            print("Source check only.",len(packet["ids"]),"addresses,",len(files),
                  "additional objects from",len(caches),"jobs.")


if __name__=="__main__":
    main()

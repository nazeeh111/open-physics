"""Reproduce the ten comparison source groups and their proof of SmallChecks."""
from pathlib import Path
import os
import sys
import argparse
from cap_replay import check, run, DATA, ROOT, HERE


def generate(dest):
    sys.path.insert(0, str(DATA))
    sys.path.insert(0, str(ROOT / "gram"))
    import replay as gram_replay
    import grams
    import small
    import squaregen
    import square
    gram_replay.check_inputs()
    (dest/"CQC").mkdir(exist_ok=True)
    work=dest/"raw"
    work.mkdir()
    # Regenerate all the matrix inputs before selecting the forty forms.
    gram_replay.generate(work)
    for path in (work/"CQC").glob("*Small*.lean"):
        (dest/"CQC"/path.name).write_bytes(path.read_bytes())
    data=grams.read_file(DATA/"small.gz")
    groups=squaregen.counts(grams)
    for label, parts in groups.items():
        squaregen.proofs(dest,label,parts)
    squaregen.generate_columns(dest,groups)
    for label,parts in groups.items():
        squaregen.merge_total(dest,label,parts)
    all_defs=squaregen.complete_set(grams)
    for tag in data:
        centers=square.verify(grams,small,data,tag,all_defs,True)
        squaregen.generate_matrices(small,data,dest,tag)
        squaregen.generate_constraints(grams,dest,tag,centers)
        squaregen.checked_case(dest,tag,groups)
    squaregen.end(dest)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('directory',type=Path,help='new output location')
    p.add_argument('--generate-only',action='store_true')
    args=p.parse_args()
    dest=args.directory.resolve()
    dest.mkdir(parents=True, exist_ok=False)
    generate(dest)
    modules=check(dest,"square")
    if not args.generate_only:
        run(dest,modules,"SquareProved")


if __name__=='__main__':
    main()

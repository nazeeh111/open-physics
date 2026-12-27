"""Joint verification of all fixed qutrit tests. The scalar cover
is still an explicit premise of the output theorem."""
from pathlib import Path
import argparse
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from cap_replay import run,require,HERE
from regional_replay import specials,connect
import fixed_catalog


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory",type=Path)
    p.add_argument("--generate-only",action="store_true")
    args=p.parse_args()
    dest=args.directory.resolve()
    dest.mkdir(exist_ok=False,parents=True)
    order=specials(dest)
    order+=connect(dest,HERE,[],"SpecialRegions")
    work=dest/'rectangles'
    work.mkdir()
    fixed_catalog.generate(work,fixed_catalog.NAMES)
    modules=fixed_catalog.check(work,fixed_catalog.NAMES)
    order+=connect(dest,work,modules,"RectProved")
    require(len(order)==470,'number of dependencies')
    if not args.generate_only:
        run(dest,order,"AllFixed")
        require((dest/'reports.txt').read_bytes()==(HERE/'fixed-axioms.txt').read_bytes(),
                'full dependency report differs')


if __name__=="__main__":
    main()

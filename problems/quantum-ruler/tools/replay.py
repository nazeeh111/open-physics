"""Regenerate the committed observations and all small LP certificates."""
from pathlib import Path
from quantum_ruler.contracts import analyze_input, verify_input
from quantum_ruler.echo_archive import reconstruct
from tools.cluster import diluted, dimers
import argparse
import json

from quantum_ruler.catalog import reporting
from quantum_ruler.spectra import read_json

ROOT = Path(__file__).resolve().parents[1]


def emit(path, record, update):
    text = json.dumps(record, indent=2, ensure_ascii=False, allow_nan=False)+'\n'
    if update:
        path.write_text(text)
    elif path.read_text() != text:
        raise ArithmeticError("result changed: "+str(path))
    print("Reproduced",path.name,flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive",type=Path,default=ROOT/".cache"/"copper")
    parser.add_argument("--penn",type=Path,default=ROOT/".cache"/"penn")
    parser.add_argument("--write",action="store_true",help="regenerate versioned report files")
    args = parser.parse_args()
    from quantum_ruler.copper_series import example
    from quantum_ruler.pair_change import example as change_example
    from quantum_ruler import scan_archive,cut,interval,mode,plateau,shapes,yb_dimer
    emit(ROOT/"examples"/"interval.json",interval.example(),args.write)
    emit(ROOT/"examples"/"mode.json",mode.example(),args.write)
    emit(ROOT/"examples"/"plateau.json",plateau.example(),args.write)
    emit(ROOT/"examples"/"shapes.json",shapes.example(),args.write)
    emit(ROOT/"examples"/"revival.json",yb_dimer.example(),args.write)
    emit(ROOT/"examples"/"cut.json",cut.example(),args.write)
    emit(ROOT/"examples"/"scan.json",scan_archive.example(args.archive),args.write)
    emit(ROOT/"reports"/"copper-scan.json",scan_archive.reproduce(args.archive),args.write)
    acquisition=reconstruct(args.penn)
    emit(ROOT/"examples"/"series.json",example(args.archive),args.write)
    emit(ROOT/"examples"/"pair-change.json",change_example(args.archive),args.write)
    from tools.control import generate
    demo, details = generate()
    emit(ROOT/"examples"/"window.json",diluted(),args.write)
    emit(ROOT/"examples"/"ring.json",dimers(),args.write)
    emit(ROOT/"examples"/"static.json",demo,args.write)
    emit(ROOT/"reports"/"static-state.json",details,args.write)
    for file in sorted((ROOT/"examples").glob("*.json")):
        data = read_json(file)
        r=analyze_input(data)
        verify_input(data,r)
        emit(ROOT/"reports"/file.name,r,args.write)
    emit(ROOT/"reports"/"acquisition.json",acquisition,args.write)
    from quantum_ruler.rungs import report as swaps
    emit(ROOT/"reports"/"swaps.json",swaps(),args.write)
    from quantum_ruler.twins import report as twins
    emit(ROOT/"reports"/"twins.json",twins(),args.write)
    from tools.experiment import plan
    emit(ROOT/"reports"/"experiment.json",plan(),args.write)
    emit(ROOT/"reports"/"atlas.json",reporting(args.archive),args.write)


if __name__ == "__main__":
    main()

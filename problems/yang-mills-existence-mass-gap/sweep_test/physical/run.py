"""Run the fixed physical-time pilot in a fresh directory of raw CSVs."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from pathlib import Path
import subprocess


CASES = [(4,0.0), (4,2.4), (6,2.4)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    args.output.mkdir(parents=True, exist_ok=False)
    exe = str(args.executable.resolve())
    def run(job):
        case, j = job
        l,beta = CASES[case]
        seed = 69100000 + 1000*case + j
        start = ("hot","cold")[j%2]
        path = args.output/f"L{l}-b{beta}-{j}.csv"
        with path.open("xb") as dst:
            subprocess.run([exe,str(l),str(beta),str(seed),start],stdout=dst,check=True)
        print(path.name,flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(run,product(range(len(CASES)),range(4))))


if __name__=="__main__":
    main()

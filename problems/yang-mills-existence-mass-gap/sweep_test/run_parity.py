"""Run the fixed parity-APE ETO plan in a new directory."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
from itertools import product
from pathlib import Path
import subprocess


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
        side, replica = job
        cmd = [exe, "--L", str(side), "--beta", "2.4", "--schedule", "eto",
               "--start", ("hot", "cold")[replica % 2],
               "--seed", str(47900000 + 100*side + replica),
               "--sweeps", "9192", "--burn", "1000", "--stride", "2",
               "--fork-stride", "1", "--ape-steps", "3", "--parity-ape"]
        output = subprocess.check_output(cmd)
        path = args.output / f"L{side}-parity-{replica}.csv.gz"
        path.write_bytes(gzip.compress(output, mtime=0))
        print(path.name, flush=True)

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(run, product((4, 6), range(4))))


if __name__ == "__main__":
    main()

"""Generate the preregistered follow-up chains in a fresh output directory."""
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
    executable = args.executable.resolve()
    args.output.mkdir(parents=True, exist_ok=False)

    def run(job):
        side, replica = job
        seed = 31400000 + 100 * side + replica
        start = ("hot", "cold")[replica % 2]
        command = [str(executable), "--L", str(side), "--beta", "2.4",
                   "--schedule", "eto", "--start", start, "--seed", str(seed),
                   "--sweeps", "9192", "--burn", "1000", "--stride", "2",
                   "--fork-stride", "1", "--ape-steps", "3"]
        data = subprocess.check_output(command)
        path = args.output / f"L{side}-ape3-{replica}.csv.gz"
        path.write_bytes(gzip.compress(data, mtime=0))
        print(path.name, flush=True)

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(run, product((4, 6), range(4))))


if __name__ == "__main__":
    main()

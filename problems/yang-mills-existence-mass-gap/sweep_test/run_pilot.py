"""Run the finite-cutoff pilot. Pass a compiled heatbath executable and a fresh output directory."""
import argparse
import gzip
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from pathlib import Path
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('executable', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--jobs', type=int, default=2)
    args = parser.parse_args()
    executable = args.executable.resolve()
    args.output.mkdir(parents=True, exist_ok=False)

    def run(job):
        case, scheme, replica = job
        side, beta = [(4, 0.0), (4, 2.4), (6, 2.4)][case]
        schedule = ['eight', 'eto'][scheme]
        start = ['hot', 'cold'][replica % 2]
        seed = 20261203 + 1000*case + 100*scheme + replica
        burn = 32 if beta == 0 else 1000
        stem = f'L{side}-b{beta}-{schedule}-{replica}'
        command = [str(executable), '--L', str(side), '--beta', str(beta),
                   '--schedule', schedule, '--start', start, '--seed', str(seed),
                   '--sweeps', str(burn+4096), '--burn', str(burn), '--fork-stride', '2']
        output = subprocess.check_output(command)
        (args.output/f'{stem}.csv.gz').write_bytes(gzip.compress(output, mtime=0))
        print(stem, flush=True)

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(run, product(range(3), range(2), range(4))))


if __name__ == '__main__':
    main()

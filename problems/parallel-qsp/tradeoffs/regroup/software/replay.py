"""Replay the saved exact tests without writing files. Uses Python 3.11+."""
import argparse
import subprocess
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve().parent
CASES = HERE.parent/"cases"
CHECKS = {
    "general": "study.py",
    "profile": "profile_check.py",
    "twosite": "test_twosite.py",
    "greedy": "test_greedy.py",
    "trials": "test_trials.py",
    "pair": "test_pair.py",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--match", action="store_true",
                        help="regenerate and compare the six continuous certificates")
    parser.add_argument("--only", choices=CHECKS, help="run one suite plus the figures")
    parser.add_argument("--timings", action="store_true", help="include elapsed seconds")
    args = parser.parse_args()
    if args.match and args.only not in (None, "general"):
        parser.error("--match needs the general suite")
    for tag, script in CHECKS.items():
        if args.only and tag != args.only:
            continue
        cmd = [sys.executable, "-BOS", str(HERE/script)]
        if tag == "general" and args.match:
            cmd.append("--match")
        print("Running", script, flush=True)
        start = time.perf_counter()
        proc = subprocess.run(cmd, check=True, stdout=subprocess.PIPE, text=True)
        if proc.stdout != (CASES/(tag+".txt")).read_text(encoding="utf-8"):
            print(proc.stdout, file=sys.stderr)
            raise ValueError(f"Unexpected output from {script}")
        details = f" in {time.perf_counter()-start:.2f} s" if args.timings else ""
        print(f"Matched {tag}.txt{details}", flush=True)
    subprocess.run([sys.executable, "-BOS", str(HERE/"charts.py")], check=True)


if __name__ == "__main__":
    main()

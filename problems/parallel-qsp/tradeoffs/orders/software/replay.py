"""Rebuild all Python results and compare the exact output streams."""
from difflib import unified_diff
from pathlib import Path
from subprocess import PIPE, run
import hashlib
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
TESTS = ("example", "calibration", "groups", "bernstein", "ambient", "chord",
         "regroup", "words", "criteria", "rounding")


def execute(folder, program, expected, *args):
    result = run([sys.executable, "-BS", program, *args], cwd=folder,
                 check=True, stdout=PIPE)
    if result.stdout != expected:
        lines = unified_diff(expected.decode().splitlines(),
                             result.stdout.decode().splitlines(),
                             fromfile="saved", tofile="new")
        raise ArithmeticError("\n".join(lines))
    print(program, *args, hashlib.sha256(expected).hexdigest(), flush=True)


def main():
    for name in TESTS:
        execute(HERE, name + ".py", (HERE / (name + ".txt")).read_bytes())
    for args, answer in [
        (("3", "2", "1"),
         '{"period":6,"scaled_sum":7,"scaled_delays":[0,2,5],"word":[0,1,0,0,1,2],"tested":23}'),
        (("3", "2", "1", "--prefix", "0", "2", "0"),
         '{"period":6,"scaled_sum":9,"scaled_delays":[6,0,3],"word":[1,1,0,2,0,0],"tested":65}'),
    ]:
        execute(HERE, "schedule.py", (answer + "\n").encode(), *args)
    sd = ROOT / "separation"
    execute(sd, "tests.py", (sd / "results.csv").read_bytes(), "--rebuild")
    print("All Python checks and sparse-disk certificates matched.")


if __name__ == "__main__":
    main()

"""Run all shipped computations and compare their outputs with the release."""
from hashlib import sha256
from json import dumps, loads
from pathlib import Path
from subprocess import PIPE, run
from sys import executable

SOFTWARE = Path(__file__).resolve().parent
SOURCE = SOFTWARE.parent
if SOURCE.name == "anc":
    SOURCE = SOURCE.parent


def command(script, argv=(), stdin=None):
    result = run([executable, "-B", "-S", str(SOFTWARE/script), *argv],
                 cwd=SOFTWARE, input=stdin, stdout=PIPE, check=True)
    return result.stdout


def main():
    for name in ("threshold", "program", "check_grid", "algebra",
                 "benchmark", "test_repair", "distant", "profile"):
        dest = (SOURCE/"figure-price.tex" if name == "profile"
                else SOFTWARE/(name+".txt"))
        binary = command(name+".py")
        if binary != dest.read_bytes():
            raise ValueError("Release comparison failed for "+dest.name)
        print("Matched", dest.name, sha256(binary).hexdigest(), flush=True)
    case = {"d": 2, "roots": [[-20, 0], [0, 21], [-22, 0], [0, "23/1"]]}
    plan = loads(command("packets.py", stdin=dumps(case).encode("ascii")))
    expected = {"method": "repair", "q": 2, "packets": [[0, 3], [2, 1]]}
    if plan != expected:
        raise ValueError(("Small assignment differs", plan))
    case["packets"] = plan["packets"]
    limits = loads(command("distant.py", ["--stdin"], dumps(case).encode("ascii")))
    if list(limits) != ["1"] or len(limits["1"]) != 2:
        raise ValueError("Incorrect bound readback")
    for method in ("sites", "repair", "ld"):
        plan = loads(command("packets.py", ["--example", "--method", method]))
        ids = [i for g in plan["packets"] for i in g]
        if (plan["method"] != method or plan["q"] != 3
                or sorted(ids) != list(range(384))):
            raise ValueError("Incorrect occurrence readback")
    print("CLI checks passed for the four-root input and all example methods.")


if __name__ == "__main__":
    main()

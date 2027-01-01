"""Replay this supplement under the pinned Lean and mathlib environment."""
from collections import Counter
from contextlib import contextmanager
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
UNITS = ("QuotaCore", "QuotaNormal", "QuotaOdd", "QuotaExchange",
         "QuotaPrefix", "QuotaMinimum", "QuotaTests", "AxiomChecks")
SAFE = {"Classical.choice", "Quot.sound", "propext"}
DECLARATION = re.compile(r"^(?:theorem|def|structure) ([A-Za-z0-9_]+)")
REPORT = re.compile(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)")
CONTROL = """import QuotaTests
example : (Quota.Tests.marked (0 : Fin 5)).V {0,1} = 9 :=
  Quota.Tests.reversed_eight
"""


def check(ok, why):
    if not ok:
        raise ValueError(why)


@contextmanager
def scratch():
    tmp = Path(tempfile.mkdtemp(prefix="quota-lean-"))
    try:
        yield tmp
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
        if tmp.exists():
            if any(not f.is_dir() for f in tmp.rglob("*")):
                raise OSError(f"Could not remove temporary files under {tmp}")
            print("Only empty temporary directories remain at", tmp, file=sys.stderr)


def inventory(text):
    """List the named mathematical declarations in this source layout."""
    check(not re.search(r"\b(sorry|admit|axiom|sorryAx|opaque|unsafe|partial)\b", text),
          "unexpected placeholder or declaration")
    path = []
    names = []
    for line in text.splitlines():
        if line.startswith("namespace "):
            path.append(line.split()[1])
        elif line.startswith("end "):
            check(path.pop() == line.split()[1], "namespace mismatch")
        elif (m := DECLARATION.match(line)):
            names.append(".".join(path + [m.group(1)]))
    check(not path, "unfinished namespace")
    return names


def check_axioms(names, audit, transcript):
    requests = re.findall(r"^#print axioms (\S+)", audit, re.M)
    check(len(names) == len(set(names)) == 81, "declaration inventory")
    check(Counter(names) == Counter(requests), "incomplete axiom requests")
    deps = REPORT.findall(transcript)
    check(Counter(n for n,_ in deps) == Counter(names), "incomplete reports")
    seen = set()
    for name, raw in deps:
        used = {n.strip() for n in raw.split(",") if n.strip()}
        check(used <= SAFE, f"unexpected axioms for {name} {used-SAFE}")
        seen.update(used)
    print(len(names), "reports checked, observed", ", ".join(sorted(seen)), flush=True)


def compile_unit(folder, env, name, reject=False):
    cmd = ["lean", "-j", "1", "-DwarningAsError=true"]
    if not reject:
        cmd.extend(["-o", name + ".olean"])
    cmd.append(name + ".lean")
    result = subprocess.run(cmd, env=env, cwd=folder, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, encoding="utf-8")
    text = result.stdout
    if reject:
        check(result.returncode != 0 and "type mismatch" in text
              and "reversed_eight" in text and "8" in text and "9" in text,
              "false-value control did not fail as expected\n" + text)
        print("Incorrect price 9 rejected", flush=True)
    else:
        check(result.returncode == 0 and "warning:" not in text.lower(), text)
        print(name, "verified", flush=True)
    return text


def main():
    version = subprocess.check_output(["lean","--version"], text=True)
    check("version 4.19.0," in version, version)
    print(version.strip(), flush=True)
    names = []
    with scratch() as folder:
        env = os.environ.copy()
        paths = [os.path.abspath(p) for p in env.get("LEAN_PATH","").split(os.pathsep) if p]
        env["LEAN_PATH"] = os.pathsep.join([str(folder)] + paths)
        for unit in UNITS:
            file = unit + ".lean"
            data = (HERE / file).read_bytes()
            print(hashlib.sha256(data).hexdigest(), file, flush=True)
            names.extend(inventory(data.decode("utf-8")))
            (folder / file).write_bytes(data)
            report = compile_unit(folder, env, unit)
        print(report, end="", flush=True)
        check_axioms(names, data.decode("utf-8"), report)
        (folder / "Rejected.lean").write_text(CONTROL, encoding="utf-8")
        compile_unit(folder, env, "Rejected", reject=True)
    print("Quota replay complete")


if __name__ == "__main__":
    main()

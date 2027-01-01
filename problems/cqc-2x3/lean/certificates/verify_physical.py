"""Check the 209 source digests and 435 named reports in the physical build.

The second digest in each JOIN line is the Linux compiler object. It is
recorded for provenance only. Run Lean to verify the proofs themselves.
"""
from hashlib import sha256
from pathlib import Path
import argparse
import re

HERE = Path(__file__).resolve().parent
HOSTED = HERE/"hosted"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(test, message):
    if not test:
        raise ValueError(message)


def group_reports(text):
    groups, pending, seen = {}, [], set()
    for line in text.splitlines():
        if line.startswith("JOIN "):
            _, name, src, obj = line.split()
            require(re.fullmatch("[a-zA-Z][a-zA-Z_0-9]*", name), "module name")
            require(name not in groups and pending, ("module", name))
            require(src != obj and all(re.fullmatch("[0-9a-f]{64}", x) for x in (src, obj)),
                    ("digests", name))
            groups[name] = (src, pending)
            pending = []
            continue
        m = re.fullmatch(r"'(CQC\.[^']+)' (?:does not depend on any axioms|"
                         r"depends on axioms: \[([A-Za-z., ]+)\])", line)
        require(m and m[1] not in seen, line)
        if m[2]:
            require(set(m[2].split(", ")) <= ALLOWED, ("dependencies", line))
        seen.add(m[1])
        pending.append(m[1])
    require(not pending and len(groups) == 209 and len(seen) == 435, "report count")
    return groups


def verify(generated):
    root = generated.resolve(strict=True)
    require(root.is_dir(), "pass the generated CQC directory")
    transcript = (HOSTED/"physical.txt").read_bytes()
    require(sha256(transcript).hexdigest() ==
            "0fec7b33c1b8cc4576cb0dc1e50e2a58bf49d579247a07f0195dd2f2dd3b5fb7",
            "different physical build")
    groups = group_reports(transcript.decode())
    for name, (expected, declarations) in groups.items():
        candidates = [p/(name+".lean") for p in (HOSTED, HERE/"CQC", root)]
        paths = [f for f in candidates if f.is_file()]
        require(paths and all(not f.is_symlink() and sha256(f.read_bytes()).hexdigest() ==
                              expected for f in paths), ("source", name))
        calls = re.findall(r"^\s*#print axioms (\S+)", paths[0].read_text(), re.M)
        require(len(calls) == len(declarations) and all(
            d == n or d.endswith("."+n) for n, d in zip(calls, declarations)),
            ("report order", name))
    print("Matched 209 sources and 435 named reports in the physical build.")
    print("The second digest records the hosted Linux object and is platform-specific.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("generated", type=Path, help="CQC folder from sector_project.py --prepare or filled_replay.py --generate-only")
    verify(p.parse_args().generated)

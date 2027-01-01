"""Re-elaborate every project source using only the pinned mathlib imports.

Run after installing the dependencies with lake env python3 -B verify.py.
The ordinary multi-module build is tested separately in the README.
"""
from pathlib import Path
import os
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parent
sources = {}
external = []
sections = []
forbidden = re.compile(r"(?m)^\s*(?:axiom|sorry|admit|unsafe|opaque)\b|\bnative_decide\b")


def read(path):
    if path in sources:
        return
    sources[path] = path.read_text()
    if forbidden.search(sources[path]):
        raise ValueError(f"unexpected proof escape or declaration in {path.name}")
    body = []
    for line in sources[path].splitlines():
        if not line.startswith("import "):
            body.append(line)
            continue
        name = line.split()[1]
        if name == "Saari" or name.startswith("Saari."):
            read(root.joinpath(*name.split(".")).with_suffix(".lean"))
        elif name.startswith("Mathlib."):
            if line not in external:
                external.append(line)
        else:
            raise ValueError(f"unrecognized dependency {line!r}")
    if path.name != "Acceptance.lean" and "noncomputable section" in body:
        body.append("end")
    # Give each source a local section so variables and open declarations
    # do not cross module boundaries during the single-file replay.
    sections.append(f"-- {path.name}\nsection\n" + "\n".join(body) + "\nend\n")


for name in ("Saari.lean", "Acceptance.lean", "Orbit.lean"):
    read(root / name)
omitted = set((root/"Saari").glob("*.lean")) - sources.keys()
if omitted:
    raise ValueError(f"unreplayed project files {omitted}")
text = "\n".join(external + [""] + sections)
out = root / ".lake" / "build"
out.mkdir(parents=True, exist_ok=True)
with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", prefix="Replay_",
                                 suffix=".lean", dir=out) as file:
    file.write(text)
    file.flush()
    path = Path(file.name)
    program = [os.environ.get("LEAN", "lean"), "-j2", "-DwarningAsError=true", str(path)]
    print(f"Rechecking {len(sources)} files and {text.count(chr(35)+'print axioms')} axiom reports", flush=True)
    result = subprocess.run(program, cwd=root, capture_output=True, text=True)
    print(result.stdout, result.stderr, sep="", end="")
    result.check_returncode()
reports = [line for line in result.stdout.splitlines() if "depends on axioms" in line]
expected = text.count("#print axioms")
if len(reports) != expected or expected != 70 or any(
    not line.endswith("[propext, Classical.choice, Quot.sound]") for line in reports
):
    raise ValueError("unexpected axiom audit result")
print(f"{len(sources)} project files, {expected} axiom reports, no compiled Saari imports")

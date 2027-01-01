"""Build a portable inventory and ZIP from the public inputs only (Python >= 3.10)."""
from __future__ import annotations
import hashlib
from pathlib import Path
import stat
import zipfile
import verify
import supplement

ROOT = Path(__file__).resolve().parents[1]
STAGES = """thermal design trajectories proof_checks haah tapes compact quantum
tetra exchange imperfections exact relocation four_signs unresolved bulk
reference selector windows criterion powers basis reversal pins polymer transfer""".split()
FORMAL = {"Screening": "lean", "Extensions": "lean-extensions",
          "Selector": "lean-selector", "Memory": "lean-memory", "Dephasing": "lean-dephasing",
          "Patterns": "lean-patterns", "Address": "lean-address",
          "Activation": "lean-activation", "Participation": "lean-participation", "Traps": "lean-traps"}
BASE = """.gitignore README.md REPRODUCE.md SOURCES.md VERIFICATION.md
FRONTIER.md READING.md requirements.txt run demo/contact.svg demo/address.svg demo/slabs.svg demo/build.py demo/comparison.svg demo/index.html demo/source.html
formal/README.md formal/check formal/lakefile.toml formal/lean-toolchain
notes/layers-protocol.md experiments/layers.cpp tests/site.py tests/supplement.py tests/scores.py runs/thermal.tsv runs/decoding-replay.txt
experiments/decoding.cpp notes/contacts-protocol.md runs/supplement.json
notes/protocol.md notes/reversal-protocol.md paper/build.py paper/comparison.png
runs/demo.json runs/pdf-audit.json runs/preprints.json runs/replay.json
src/reversal.cpp src/trajectories.cpp tests/archive.py tests/demo.mjs
tests/pages.py tests/replay.py tests/replay_guard.py tests/requirements-pdf.txt tests/verify.py""".split()
EXECUTABLE = {"run", "formal/check"}


def inventory():
    names = list(BASE)
    for stage in STAGES:
        result = "identities" if stage == "proof_checks" else stage
        names.extend([f"src/{stage}.py", f"runs/{result}.json"])
    for module in verify.EXPERIMENTS:
        names.extend([f"experiments/{module}.py", f"runs/{module}.json"])
    names.extend(f"experiments/{k}.py" for k in supplement.CHECKS)
    for module, report in FORMAL.items():
        names.extend([f"formal/{module}.lean", f"runs/{report}.txt"])
    for paper in verify.MODELS:
        names.extend([f"paper/{paper}.tex", f"paper/{paper}.pdf",
                      f"arxiv/{paper}-arxiv.zip"])
    verify.require(len(set(names)) == len(names), "duplicate file name")
    return sorted(names)


def write():
    names = inventory()
    payload = {}
    for name in names:
        path = ROOT/name
        verify.require(path.is_file() and path.resolve() == path, name)
        if name in EXECUTABLE:
            verify.require(path.stat().st_mode & stat.S_IXUSR, "executable bit on "+name)
        payload[name] = path.read_bytes()
    entries = [f"{hashlib.sha256(data).hexdigest()}  {key}\n" for key, data in payload.items()]
    payload["SHA256SUMS"] = "".join(entries).encode("utf8")
    (ROOT / "work").mkdir(exist_ok=True)
    candidate = ROOT / "work" / "quantum-magnet.new.zip"
    with zipfile.ZipFile(candidate, "w") as z:
        for f, data in sorted(payload.items()):
            info = zipfile.ZipInfo("quantum-magnet/"+f, (2026, 12, 31, 0, 0, 0))
            info.create_system = 3
            info.external_attr = (0o100755 if f in EXECUTABLE else 0o100644) << 16
            z.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    with zipfile.ZipFile(candidate) as z:
        verify.require(z.testzip() is None, "invalid download")
        for f, data in payload.items():
            verify.require(z.read("quantum-magnet/"+f) == data, f)
    candidate.replace(ROOT / "quantum-magnet.zip")
    (ROOT / "SHA256SUMS").write_bytes(payload["SHA256SUMS"])
    print(f"Wrote {len(payload)} files to quantum-magnet.zip.")


if __name__ == "__main__":
    verify.check_records()
    verify.check_physics()
    verify.check_dephasing()
    write()
    verify.check_package()

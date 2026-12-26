"""Rebuild the packed witnesses and optionally ask Lean to verify each one.

Run under lake env, from the Lean project. No floating point packages are
needed. The source hash list is only a reproducibility check. The proofs do
not assume collision resistance of a hash or correctness of this script.
"""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
DATA = LEAN.parent / "checks" / "cover"


def require(cond, message):
    if not cond:
        raise ValueError(message)


ARCHIVES = {
    "small.gz": "090c74197c9ab6efc33aa03ee7b82f4dec67248734027e554e9b41024194449c",
    "endpoints/H00.gz": "111fdd6d79665308068ae0182cbd64eb07efc86d2ae538ec524b0f07db5737ac",
    "endpoints/H01.gz": "62f1a34cb6f7e95c85fd3a88006f8ae89ed1c04632827f44c8c486045021a582",
}


def check_metadata(name, raw):
    def positive(n):
        return type(n) is int and n > 0
    if name == "small.gz":
        require(set(raw) == {f"{i}{j}" for i in range(4) for j in range(i+1)}, "small keys")
        for blocks in raw.values():
            require(len(blocks) == 4, "small block count")
            require(all(positive(b[0]) for b in blocks), "small denominator")
    else:
        require(raw["id"] == Path(name).stem, "cap id")
        require(positive(raw["den"]) and positive(raw["common"]), "cap denominator")
        require(len(raw["scales"]) == 3 and all(map(positive, raw["scales"])), "cap scales")


def check_inputs():
    sys.path.insert(0, str(DATA))
    from grams import read_file
    for name, digest in ARCHIVES.items():
        data = (DATA/name).read_bytes()
        require(hashlib.sha256(data).hexdigest() == digest, f"published archive changed: {name}")
        check_metadata(name, read_file(DATA/name))


def run(*args, env=None):
    r = subprocess.run(list(map(str,args)), cwd=LEAN, env=env, check=True,
                       stdout=subprocess.PIPE, encoding="utf8")
    return r.stdout


def generate(base):
    check_inputs()
    src = base / "CQC"
    src.mkdir()
    raw = run(sys.executable, HERE/"groupgram.py", DATA/"endpoints", src)
    require(len(raw.splitlines()) == 14, 'cap count')
    run(sys.executable, HERE/"relations.py", DATA/"small.gz", base/"relations.json")
    require((base/"relations.json").read_bytes() == (HERE/"small-null.json").read_bytes(),
            "recomputed nullspace relations do not match")
    small = run(sys.executable, HERE/"reduce-small.py", DATA/"small.gz", src)
    require(len(small.splitlines()) == 40, 'small-square count')
    full = run(sys.executable, HERE/"liftgram.py", DATA, base/"small-maps.json", src)
    require(len(full.splitlines()) == 54, 'lift count')
    (base/"reduced.txt").write_text(raw+small)
    (base/"lifts.txt").write_text(full)
    require(len(list(src.glob("*.lean"))) == 108, "generated file count")
    actual = ''.join(hashlib.sha256(p.read_bytes()).hexdigest() + "  " + p.name + "\n"
                      for p in sorted(src.glob("*.lean")))
    (base/"manifest.sha256").write_text(actual)
    require(actual == (HERE/"manifest.sha256").read_text(), "generated Lean sources differ")
    print("Reproduced all 108 Lean sources and the four shared systems of relations.", flush=True)
    return [line.split()[1:] for line in full.splitlines()]


def audit(base, cases, group, only_reduced):
    dest = base/"lib"/"CQC"
    dest.mkdir(parents=True)
    for name in ("GramPacked", "GramLift"):
        obj = LEAN/".lake"/"build"/"lib"/"lean"/"CQC"/(name+".olean")
        require(obj.is_file(), f"Build CQC.GramLift first. Missing {obj}")
        (dest/obj.name).symlink_to(obj)
    env = os.environ.copy()
    env["LEAN_PATH"] = str(dest.parent) + os.pathsep + env.get("LEAN_PATH", "")
    std = "[propext, Classical.choice, Quot.sound]"
    total = 0
    with (base/"audit.txt").open("x") as report:
        for lift, form in cases:
            if group != 'all' and group != form and not (
                group == "cap" and form.startswith("GramH") or
                group == "small" and form.startswith("GramSmall")):
                continue
            scope = "CQC.Cover.Packed." + form + "."
            for name in ([form] if only_reduced else [form, lift]):
                print("Checking",name,flush=True)
                p = subprocess.run(["lean", "-s131072", "-DwarningAsError=true",
                        f"--root={base}", "-o", str(dest/(name+".olean")),
                        str(base/"CQC"/(name+".lean"))], cwd=LEAN, env=env, text=True,
                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                (base/(name+".log")).write_text(p.stdout)
                expected = [("positive", std)] if name==form else [
                    ("agreement", "[propext]"), ("full_positive", std)]
                text = "".join(f"'{scope}{key}' depends on axioms: {axioms}\n"
                               for key,axioms in expected)
                require(p.returncode==0 and p.stdout==text, f"Review {base/(name+'.log')}")
                report.write(p.stdout)
                report.flush()
                total += 1
    require(total > 0, "No matching module. Use a name from lifts.txt.")
    print("Verified",total,"modules.",flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path,help="new output directory")
    p.add_argument("--group",default="all",help="all, cap, small or one form such as GramH00Block0")
    p.add_argument("--generate-only",action="store_true")
    p.add_argument("--reduced-only",action="store_true")
    a = p.parse_args()
    base = a.output.resolve()
    base.mkdir(parents=True, exist_ok=False)
    cases = generate(base)
    if not a.generate_only:
        audit(base,cases,a.group,a.reduced_only)


if __name__ == "__main__":
    main()

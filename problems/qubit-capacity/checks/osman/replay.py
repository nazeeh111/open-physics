"""Check the input digests and replay Osman's seed and our MPFR interval comparison."""
from pathlib import Path
import argparse
import gzip
import hashlib
import os
import subprocess
import sys
import tempfile

REV = "334810e18dd136fb2a8a469a902c8b6b2b7b6043"
MANIFEST = "0a1b461d639d96668ea43931e1e147e80090cf2d499ab04532245b00b7112fa0"
HERE = Path(__file__).resolve().parent


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def audit(tree):
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=tree, text=True).strip()
    require(revision == REV, "checkout differs from the recorded revision")
    listing = tree/"checks/final.sha256"
    require(sha(listing) == MANIFEST, "unexpected input manifest")
    items = [row.split() for row in listing.read_text().splitlines()]
    require(len(items) == 19, "unexpected number of inputs")
    for digest, name in items:
        require(sha(tree/name) == digest, "changed input " + name)
    print("Checked 19 frozen files at", revision, flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("checkout", type=Path)
    p.add_argument("--binary", type=Path, help="use an existing build of compare.cpp")
    p.add_argument("--inputs-only", action="store_true", help="check pin, hashes and data only")
    args = p.parse_args()
    root = args.checkout.resolve(strict=True)
    audit(root)
    cert = root / "certificate"
    for name, n, bound in [("profile.txt", 16618, 2*10**14), ("wave.txt", 335, 1 << 52)]:
        values = [int(x) for x in (cert/name).read_text().split()]
        require(len(values) == n and max(map(abs, values)) < bound, "unexpected " + name)
    data = gzip.decompress((cert/"lift.txt.gz").read_bytes())
    values = [int(x) for x in data.split()]
    require(len(values) == 131073 and 0 <= min(values) and max(values) < 1 << 52,
            "unexpected lift")
    if args.inputs_only:
        print("Only the pinned inputs were checked")
        return
    out = subprocess.check_output([sys.executable, "-I", "-B", str(cert/"seed.py")], cwd=root)
    require(out == (root/"checks/seed_angle.txt").read_bytes() == (HERE/"seed.txt").read_bytes(),
            "seed arithmetic differs")
    print(out.decode(), end="", flush=True)
    with tempfile.TemporaryDirectory(prefix="qubit-comparison-") as tmp:
        lift = Path(tmp) / "lift.txt"
        lift.write_bytes(data)
        exe = args.binary.resolve(strict=True) if args.binary else Path(tmp)/"compare"
        if not args.binary:
            subprocess.run([os.getenv("CXX", "c++"), "-std=c++20", "-O3", "-fno-fast-math",
                            "-ffp-contract=off", str(HERE/"compare.cpp"), "-lmpfr", "-lgmp",
                            "-o", str(exe)], check=True)
        before = sha(exe)
        subprocess.run([str(exe), str(cert), str(lift)], check=True)
        require(before == sha(exe) and lift.read_bytes() == data, "binary or lift changed")
    audit(root)


if __name__ == "__main__":
    main()

"""Account for compiled disk-check runs. This checks a transcript, not a proof.

Read the published transcript by default or supply any disjoint set of
evaluation logs. To repeat the arithmetic use disk_archive.py --mode lean.
"""
from hashlib import sha256
from pathlib import Path
import argparse
import gzip
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from disk_archive import PACKS, check_directions
from record_replay import require

LOG = HERE/"direction-execution.txt"
IDS = "27c0ec4ef60fc7556bdff8801cfad9d8f5154966ce0c72ef6b35a491c93e9f29"


def registered():
    original = {}
    for family, (name, digest, size, leaves, flags) in PACKS.items():
        raw = gzip.decompress((HERE/name).read_bytes())
        require(sha256(raw).hexdigest() == digest, name)
        proposals = json.loads(raw)
        tags = {label for label, _, _, _ in proposals}
        require(len(tags) == size and all(t.startswith(family) for t in tags), name)
        check_directions(tags, ((t, k) for t, k, _, _ in proposals))
        require(sum(s.count("p ") for _, _, _, s in proposals) == leaves, "leaf count")
        require(sum(m == "tight" for _, _, m, _ in proposals) == flags, "precision count")
        for tag, which, mode, _ in proposals:
            key = f"{tag}-{which}"
            require(key not in original and mode in ("tight", "plain"), key)
            original[key] = mode
    ids = ("\n".join(sorted(original))+"\n").encode()
    require(len(original) == 3226 and sha256(ids).hexdigest() == IDS, "label list")
    return original


def check(records, original):
    seen = {}
    for line in records:
        row = line.split()
        require(len(row) == 3 and line.endswith("\n"), "incomplete line")
        name, mode, flag = row
        require(name not in seen and original.get(name) == mode and flag == "accepted",
                "unknown, mismatched, repeated or rejected direction "+name)
        seen[name] = line
    require(seen.keys() == original.keys(), "missing directions")
    return "".join(seen[key] for key in sorted(seen))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("logs", type=Path, nargs="*", help="output logs, together covering all directions")
    p.add_argument("--write", type=Path, help="write sorted output to a new path")
    args = p.parse_args()
    files = args.logs or [LOG]
    expected = registered()
    result = check((s for path in files for s in path.read_text().splitlines(keepends=True)),
                   expected)
    if args.write:
        with args.write.open("x") as out:
            out.write(result)
    elif not args.logs:
        require(result.encode() == LOG.read_bytes(), "published transcript order")
    for k in "BUT":
        print(k, sum(n.startswith(k) for n in expected), "directions")
    print("All 3,226 labels, precision choices and reported outcomes agree.")
    print("The arithmetic and Lean kernel checks are separate.")

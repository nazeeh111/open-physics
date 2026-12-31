"""Preserve only accepted proof inputs, compiler outputs and matching declarations."""
import json
from pathlib import Path
import re
import shutil
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from kernel_library import digest
from record_replay import require
from cap_replay import validate_report


def collect(root, dest):
    dest.mkdir(mode=0o700)
    out = dest/"CQC"
    out.mkdir()
    records = {}
    for line in (root/"accepted.jsonl").read_text().splitlines():
        item = json.loads(line)
        n = item["name"]
        match = re.fullmatch(r"(ProofMatrix|ProofDisk|RowDone)(\d{4})(?:Part\d+)?", n)
        require(match and int(match[2]) == item["address"] and n not in records, n)
        paths = [root/"CQC"/(n+s) for s in (".lean", ".olean", ".txt")]
        require(all(p.is_file() and not p.is_symlink() for p in paths), n)
        f, obj, log = paths
        require(digest(f) == item["source"] and digest(obj) == item["artifact"], n)
        validate_report(f, log.read_text())
        require(log.read_text().strip() == item["report"], n)
        for p in paths:
            shutil.copyfile(p, out/p.name)
            require(digest(p) == digest(out/p.name), p.name)
        records[n] = item
    pairs = []
    for name in records:
        if name.startswith("RowDone"):
            number = name[-4:]
            require(all(side+number in records for side in ("ProofMatrix", "ProofDisk")), name)
            pairs.append(int(number))
    require(records, "no accepted declarations")
    manifest = dest/"receipts.json"
    manifest.write_text(json.dumps(records, sort_keys=True, indent=1)+"\n")
    print("MANIFEST", digest(manifest), len(records), "declarations")
    print("PAIRED", json.dumps(sorted(pairs)))


if __name__ == "__main__":
    collect(Path(sys.argv[1]), Path(sys.argv[2]))

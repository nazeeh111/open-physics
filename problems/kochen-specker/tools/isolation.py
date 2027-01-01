"""Close the 26-ray twelve-basis cases with three or more isolated bases."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path

import replay
import twelve

if not __debug__:
    raise SystemExit("Keep assertions on.")


def identity(index, counts):
    size = 0
    digest = hashlib.sha256()
    with gzip.open(twelve.files(index)[0], "rb") as stream:
        while block := stream.read(1048576):
            size += len(block)
            digest.update(block)
    assert 4 * counts["words"] == size
    return dict(counts, sha256=digest.hexdigest())


def isolated(rows, expected):
    """Return the deferred indices meeting the condition, independent of order."""
    ids = set()
    selected = set()
    for row in rows:
        tag, order, size, number, *encoded = row.split()
        assert (tag, order, size) == ("H", "26", "12") and len(encoded) == 12
        index = int(number)
        assert index not in ids and 1 <= index <= twelve.total
        ids.add(index)
        bases = [int(mask, 16) for mask in encoded]
        assert len(set(bases)) == 12
        assert all(0 < b < 1 << 26 and b.bit_count() == 3 for b in bases)
        used, shared = 0, 0
        for b in bases:
            shared |= used & b
            used |= b
        assert used == (1 << 26) - 1
        if sum(not b & shared for b in bases) >= 3:
            selected.add(index)
    assert ids == expected
    return selected


def verify(prior=False, generate=None):
    recorded = json.loads(Path("cert/isolation.json").read_text())
    counts = replay.euler(replay.inventory(), 26)
    by_count = [counts[26-3*j, 12-j] for j in range(6)]
    assert by_count == [7962, 5010, 1380, 120, 1, 0]
    print("Roots with at least 0 through 5 isolated bases", by_count, flush=True)
    if generate:
        generate(0)
    pending, main = twelve.check(0, prior)
    assert identity(0, main) == recorded["0"] and main["geometry"] == 0
    selected = isolated(twelve.files(0)[1].read_text().splitlines(), pending)
    assert selected == pending.intersection(range(1, by_count[3] + 1))
    assert len(pending) == 1482 and len(selected) == 78
    assert set(recorded) == {"0"} | {str(i) for i in selected}
    print("Directory", dict(main), "deferred", len(pending), "selected", len(selected), flush=True)
    sums = Counter()
    for index in sorted(selected):
        if generate:
            generate(index)
        missing, result = twelve.check(index, prior)
        assert not missing and not result["geometry"]
        assert identity(index, result) == recorded[str(index)]
        sums.update(result)
    print("Selected continuations", len(selected), dict(sums))
    print("All", by_count[3], "roots with at least three isolated bases are excluded.")
    print("No conclusion from this proof on the other", len(pending - selected), "deferred roots.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipts", action="store_true",
                        help="Check local records from existing replays, without running the readers again.")
    arguments = parser.parse_args()
    if arguments.receipts:
        print("Auditing earlier individual replays and their tree digests.")
    verify(arguments.receipts)

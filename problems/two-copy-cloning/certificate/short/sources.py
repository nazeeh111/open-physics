"""Recover short signed terms of the earlier differentiated comparison.

Inputs are the published data for the shifted-square bound. The old
multiplication and the six positivity tests are separate prerequisites.
"""

import gzip
import hashlib
import json
from array import array
from collections import Counter
from pathlib import Path
from runpy import run_path

BASE = Path(__file__).resolve().parent.parent / "expanded"
PROJECTED = run_path(str(BASE / "projection.py"))
DEBITS = run_path(str(BASE / "debits.py"))
LEDGER = PROJECTED["LEDGER"]
CORE = LEDGER["WORDS"]
require = CORE["check"]
D = LEDGER["D"]


def sha(path):
    result = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(262144), b""):
            result.update(block)
    return result.hexdigest()


class Reader:
    """Read one item of the pinned compact ASCII JSON array at a time."""

    def __init__(self, f):
        self.f = f
        self.data = ""
        self.at = 0
        self.decoder = json.JSONDecoder()

    def more(self):
        piece = self.f.read(524288)
        require(piece, "truncated source")
        self.data = self.data[self.at:] + piece.decode("ascii")
        self.at = 0

    def take(self, literal):
        if len(self.data) - self.at < len(literal):
            self.more()
        require(self.data.startswith(literal, self.at), "expected " + literal[:30])
        self.at += len(literal)

    def item(self):
        while True:
            try:
                v, self.at = self.decoder.raw_decode(self.data, self.at)
                return v
            except json.JSONDecodeError:
                require(len(self.data) - self.at < 3000000, "overlong item")
                self.more()


def keep(_x, _y, a, b):
    return len(a) + len(b) <= 4


def subset(reader):
    raw = BASE / "ledger.txt.gz"
    h = hashlib.sha256()
    tags = []
    values = Counter()
    reader.take('{"scale":1000000000000000,"labels":[')
    with gzip.open(raw, "rb") as f:
        for i in range(LEDGER["COUNT"]):
            if i:
                reader.take(",")
            key = reader.item()
            line = f.readline()
            require(line, "short ledger")
            h.update(line)
            if keep(*key):
                k = CORE["checked_key"](key)
                tags.append(k)
                values[k] = D**2 * int(line)
        require(not f.read(1) and h.hexdigest() == LEDGER["LEDGER"], "input ledger")
    require(len(values) == len(tags), "distinct short tags")
    reader.take('],"squares":[')
    return tags, values


def blocks(reader):
    ds = DEBITS["OLD"]["read"](BASE / "debits.json.gz", DEBITS["SHA"])
    terms = []
    for i, n in enumerate(DEBITS["ORDERS"][:3]):
        reader.take(",[" if i else "[")
        desc = reader.item()
        require(len(desc) == n and len(ds[i]) == n, "row count")
        reader.take(",[")
        factor = []
        for j in range(n):
            if j:
                reader.take(",")
            row = reader.item()
            require(len(row) == n and all(type(x) is int for x in row), "factor")
            factor.append(array("q", row))
        reader.take("]]")
        terms.append((desc, factor, ds[i]))
        print("Ordinary rows", n, flush=True)
    return terms


def recover():
    require(__debug__, "use assertions")
    filename = BASE / "factors.json.gz"
    require(sha(filename) == LEDGER["SOURCE"], "factor digest")
    with gzip.open(filename, "rb") as f:
        reader = Reader(f)
        tags, values = subset(reader)
        require(len(tags) == 6335, "short label count")
        print("Short labels", len(tags), flush=True)
        data = blocks(reader)
    p = PROJECTED["read"]()
    require(p["masses"] == [0, 0], "zero mass shift")
    change, _ = PROJECTED["additions"](data, DEBITS["FEES"], p)
    del data
    for k, t in change.items():
        if t and keep(*k):
            require(k in values, "unknown term")
            values[k] += t
    # Axis rotations, adjoints and exchanges preserve total length. A
    # derivative of a canonical label cannot introduce a new boundary
    # letter. A rotation changes the axis, never its question or support.
    count = CORE["eliminate"](values, tags)
    require(count == 1355, "short pivot count")
    print("Short pivots", count, flush=True)
    require(all(int(x) == x for x in values.values()), "integrality")
    return {k: int(x) for k, x in values.items() if x}

"""Shared JSON grammar and exact rational input, with no numerical algorithms."""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import json
import re


def require(ok, why):
    if not ok:
        raise ValueError(why)


def read(path):
    def unique(fields):
        record = dict(fields)
        require(len(record) == len(fields), "duplicate JSON key")
        return record

    return json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=unique)


def digest(data):
    raw = json.dumps(data, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    return sha256(raw.encode("ascii")).hexdigest()


def rational(s):
    require(type(s) is str and re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*)?", s),
            "expected a rational string")
    return Q(s)


def problem(data):
    require(type(data) is dict and set(data) == {"interval", "packets"}, "bad case")
    interval, rows = data["interval"], data["packets"]
    require(type(interval) is list and len(interval) == 2, "expected two endpoints")
    a, b = map(rational, interval)
    require(a < b, "empty interval")
    require(type(rows) is list and len(rows) >= 2, "need at least two packets")
    packets = []
    for packet in rows:
        require(type(packet) is list and packet and len(packet) == len(rows[0]),
                "packets must have the same positive degree")
        row = []
        for site in packet:
            require(type(site) is list and len(site) == 2, "bad quadratic")
            x, h = map(rational, site)
            require(h >= 0, "negative squared height")
            row.append((x, h))
        packets.append(tuple(row))
    return a, b, tuple(packets)

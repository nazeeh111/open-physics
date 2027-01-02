"""A strict rational input format, compatible with balanced root inventories."""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import json
import re


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read(path):
    def unique(fields):
        obj = dict(fields)
        require(len(obj) == len(fields), "duplicate JSON key")
        return obj
    return json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=unique)


def encode(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def digest(data):
    return sha256(encode(data).encode("ascii")).hexdigest()


def rational(x):
    if type(x) is int:
        return Q(x)
    require(type(x) is str and re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*)?", x),
            "expected rational string")
    return Q(x)


def problem(data):
    require(type(data) is dict, "invalid problem")
    key = "roots" if "roots" in data else "sites" if "sites" in data else "quadratics"
    require(set(data) in ({"k", key}, {"k", key, "q"}), "unexpected problem fields")
    k, raw = data["k"], data[key]
    require(type(raw) is list and type(k) is int and k >= 2, "invalid width or root list")
    roots = []
    for entry in raw:
        require(type(entry) is list and len(entry) in ((2,) if key == "roots" else (2, 3)),
                "invalid site entry")
        x = rational(entry[0])
        y = rational(entry[1]) if key == "roots" or len(entry) == 3 else Q(0)
        c = 1 if key == "roots" else entry[-1]
        h = y if key == "quadratics" else y*y
        require(h >= 0 and type(c) is int and c > 0, "bad height or multiplicity")
        roots.append((x, h, c))
    n = sum(c for _, _, c in roots)
    require(k <= n, "more packets than roots")
    if "q" in data:
        require(type(data["q"]) is int and data["q"] == (n+k-1)//k,
                "the optional q must equal the balanced cap")
    return k, n, roots

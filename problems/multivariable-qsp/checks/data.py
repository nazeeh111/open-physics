"""The small JSON interface shared by the search and the independent checker."""
import json
import os
import tempfile
from pathlib import Path

from algebraic import read_scalar


def unpack(terms, m):
    if not isinstance(terms, list):
        raise ValueError('terms must be an array')
    p = {}
    for term in terms:
        if not isinstance(term, list) or len(term) != 2:
            raise ValueError('each term must be an exponent and coefficient pair')
        e, value = term
        if not isinstance(e, list) or len(e) != m or any(type(k) is not int for k in e):
            raise ValueError('invalid exponent')
        e = tuple(e)
        if e in p:
            raise ValueError('duplicate exponent')
        a = read_scalar(value)
        if not a:
            raise ValueError('omit explicit zeros')
        p[e] = a
    return p


def pack(p):
    return [[list(e), p[e].json()] for e in sorted(p)]


def problem(doc):
    if not isinstance(doc, dict) or set(doc) != {'m', 'n', 'P'}:
        raise ValueError('provide m, n and P alone')
    m, n = doc['m'], doc['n']
    if type(m) is not int or type(n) is not int or m < 2 or n < 0:
        raise ValueError('expected integers m >= 2 and n >= 0')
    return m, n, unpack(doc['P'], m)


def _object(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError('duplicate JSON field')
    return obj


def _inexact(_):
    raise ValueError('use integers or exact rational strings in JSON')


def read(path):
    return json.loads(Path(path).read_text(encoding='utf-8'), object_pairs_hook=_object,
                      parse_float=_inexact, parse_constant=_inexact)


def write_new(path, data):
    """Publish a complete JSON file exclusively, also for interrupted runs."""
    path = Path(path)
    text = json.dumps(data, ensure_ascii=True, sort_keys=True, separators=(',', ':'))
    fd, tmp = tempfile.mkstemp(prefix='.mqsp-', dir=path.parent)
    try:
        with os.fdopen(fd, 'w', encoding='utf-8') as out:
            print(text, file=out)
            out.flush()
            os.fsync(out.fileno())
        os.link(tmp, path)
    finally:
        os.unlink(tmp)

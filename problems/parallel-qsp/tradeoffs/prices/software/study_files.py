"""Publish a verified benchmark record without replacing existing data."""

import os
from pathlib import Path
from tempfile import NamedTemporaryFile

from price_check import need


def write_once(file, text):
    """Install complete bytes or require a byte-identical prior file."""
    data = text.encode("utf-8")
    need(not file.is_symlink(), "refuse a symbolic link")
    if file.exists():
        need(file.is_file() and file.read_bytes() == data, "different file exists")
        return
    tmp = None
    try:
        with NamedTemporaryFile(dir=file.parent, delete=False) as stream:
            tmp = Path(stream.name)
            stream.write(data)
            stream.flush()
            os.fsync(stream.fileno())
        need(tmp.read_bytes() == data, "changed temporary result")
        os.link(tmp, file)
        need(file.read_bytes() == data, "published result changed")
    finally:
        if tmp is not None:
            tmp.unlink(missing_ok=True)

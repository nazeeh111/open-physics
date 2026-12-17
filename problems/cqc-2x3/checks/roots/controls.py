#!/usr/bin/env python3
"""Mutations of the rational data and of the bundle, all in memory or temporary files."""
import io
import json
from pathlib import Path
import tarfile
import tempfile

import grams
import verify


def reject(what, function, *args):
    try:
        function(*args)
    except ValueError:
        print("Rejected", what)
        return
    raise RuntimeError("accepted "+what)


def run():
    for file, fn in [("coupled.json", grams.weighted), ("angular.json", grams.angular)]:
        path = Path(__file__).with_name(file)
        data = json.loads(path.read_text())
        before = data[0][0]
        data[0][0] *= 2
        reject(file+" altered scale", fn, data)
        data[0][0] = before
        data[0][1][0] = -1
        reject(file+" negative pivot", fn, data)
    files = verify.members()
    with tempfile.TemporaryDirectory() as location:
        root = Path(location)
        for i, flaw in enumerate(("missing", "edited", "duplicate", "link", "unexpected")):
            fake = root / f"fake{i}.tar.gz"
            with tarfile.open(fake, "w:gz") as package:
                names = list(files)
                if flaw == "missing":
                    names.pop()
                if flaw == "duplicate":
                    names.append(names[0])
                if flaw == "unexpected":
                    names.append("anc/other")
                for name in names:
                    item = tarfile.TarInfo(name)
                    data = files.get(name, b"")
                    if flaw == "link" and name == names[0]:
                        item.type = tarfile.SYMTYPE
                        item.linkname = names[1]
                        data = b""
                    if flaw == "edited" and name == names[0]:
                        data = b"!" + data[1:]
                    item.size = len(data)
                    package.addfile(item, io.BytesIO(data))
            reject(flaw+" member", verify.extract, fake, root / f"trial{i}", files)


if __name__ == "__main__":
    run()

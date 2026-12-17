"""Build a source archive at a new path from the listed proof files."""
import gzip
import io
from pathlib import Path
import sys
import tarfile

import paper


def pack(path):
    files = paper.inputs()
    with Path(path).open('xb') as out:
        with gzip.GzipFile(filename='', mode='wb', fileobj=out, mtime=0) as stream:
            with tarfile.open(fileobj=stream, mode='w', format=tarfile.USTAR_FORMAT) as tar:
                for name, source in sorted(files.items()):
                    body = source.read_bytes()
                    member = tarfile.TarInfo(name)
                    member.size = len(body)
                    member.mode = 0o644
                    member.mtime = paper.EPOCH
                    tar.addfile(member, io.BytesIO(body))
    with paper.bundle(path):
        pass


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: python3 -B checks/make_source.py NEW_ARCHIVE.tar.gz')
    pack(Path(sys.argv[1]))

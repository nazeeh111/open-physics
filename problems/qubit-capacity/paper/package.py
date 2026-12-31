"""Package the LaTeX project without auxiliary files or local paths."""
import gzip
from io import BytesIO
from pathlib import Path
import re
import tarfile

PAPER = Path(__file__).resolve().parent


def members():
    pending = ["capacity.tex", "threshold.tex"]
    source = {}
    while pending:
        name = pending.pop()
        if name in source:
            continue
        if not re.fullmatch(r"[a-z0-9-]+\.tex", name):
            raise ValueError(f"unexpected name {name!r}")
        data = (PAPER / name).read_bytes()
        source[name] = data
        for item in re.findall(rb"\\input\{([^}]+)\}", data):
            pending.append(item.decode("ascii") + ".tex")
    unexpected = {p.name for p in PAPER.glob("*.tex")} - set(source)
    if unexpected:
        raise ValueError(f"unlinked sources {unexpected}")
    return dict(sorted(source.items()))


def build():
    data = members()
    out = BytesIO()
    with gzip.GzipFile(fileobj=out, mode="wb", mtime=0) as gz:
        with tarfile.open(mode="w:", fileobj=gz, format=tarfile.USTAR_FORMAT) as archive:
            for name, body in data.items():
                item = tarfile.TarInfo(name)
                item.size = len(body)
                item.mode = 0o644
                item.mtime = 0
                archive.addfile(item, BytesIO(body))
    out.seek(0)
    with tarfile.open(fileobj=out) as archive:
        if archive.getnames() != list(data):
            raise ValueError("archive membership changed")
        for item in archive:
            if not item.isfile() or archive.extractfile(item).read() != data[item.name]:
                raise ValueError(f"archive mismatch for {item.name}")
    (PAPER / "capacity-source.tar.gz").write_bytes(out.getvalue())
    print(f"Verified {len(data)} source files in capacity-source.tar.gz")


if __name__ == "__main__":
    build()

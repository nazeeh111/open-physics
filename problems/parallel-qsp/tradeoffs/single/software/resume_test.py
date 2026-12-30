"""Check recovery with in-memory paths and real, validated cases."""

from contextlib import redirect_stdout
from io import BytesIO, StringIO
from pathlib import Path as Real
from unittest.mock import patch

import beta_check
import beta_solve
import beta_study

SOLVER = Real(__file__).resolve().parent.parent
CASES = ((2, 16), (4, 2), (4, 3))
NAMES = [f"k{k:02d}-q{q:03d}.json" for k, q in CASES]
CSV = "results.csv"
SOURCE = {name: (SOLVER / "cases" / name).read_bytes() for name in NAMES}
SOURCE[CSV] = beta_check.table(
    [r for f in NAMES for r in beta_check.verify(beta_check.decode(SOURCE[f]))]
).encode("ascii")


def need(ok, why):
    if not ok:
        raise ValueError(why)


class Output(BytesIO):
    def __init__(self, target):
        self.target = target
        super().__init__()

    def close(self):
        if not self.closed:
            self.target.store(self.getvalue())
        super().close()


class Entry:
    def __init__(self, folder, name):
        self.name = name
        self.folder = folder

    def exists(self):
        return self.name in self.folder.fs

    def is_symlink(self):
        return False

    def is_file(self):
        return self.exists()

    def store(self, data):
        need(not self.exists(), "overwrite")
        self.folder.fs[self.name] = data

    def open(self, flags):
        if flags == "rb":
            return BytesIO(self.folder.fs[self.name])
        need(flags == "xb", flags)
        return Output(self)


class Root:
    def __init__(self, files):
        self.fs = dict(files)

    def is_symlink(self):
        return False

    def iterdir(self):
        return (self / key for key in self.fs)

    def __truediv__(self, name):
        return Entry(self, name)

    def mkdir(self, exist_ok):
        need(exist_ok, "resume")


def Path(x):
    return x


def save(x, obj):
    x.store(beta_solve.serialize(obj).encode())


def build(folder):
    with (
        patch.object(beta_study, "CASES", CASES),
        patch.object(beta_study, "Path", Path),
        patch.object(beta_check, "Path", Path),
        patch.object(beta_solve, "save", save),
        redirect_stdout(StringIO()),
    ):
        beta_study.build(folder, True)


def check():
    for broken in (NAMES[-1], CSV):
        seed = {name: data for name, data in SOURCE.items() if name != NAMES[0]}
        seed[broken] = b"{}"
        root = Root(seed)
        try:
            build(root)
        except ValueError:
            need(root.fs == seed, "preflight must not write")
        else:
            raise ValueError("failed to reject existing corruption")
        print(f"Rejected {broken} before filling any missing case.")
    for mask in range(1 << len(SOURCE)):
        seed = {k: v for i, (k, v) in enumerate(SOURCE.items()) if mask >> i & 1}
        root = Root(seed)
        build(root)
        need(root.fs == SOURCE, "restore")
    print(f"Rebuilt all {1 << len(SOURCE)} valid missing-file configurations exactly.")


if __name__ == "__main__":
    check()

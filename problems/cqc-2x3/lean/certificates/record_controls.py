"""Run positive and deliberately corrupted input tests without altering the generated files."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import re
import shutil
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from read_tiles import RECORD, check, read


def flip(text, group, bit):
    match = RECORD.search(text)
    check(match, "missing data")
    begin, end = match.span(group)
    return text[:begin] + format(int(text[begin:end], 16) ^ (1 << bit), "x") + text[end:]


def controls(tiles, folder, lean):
    read(tiles, folder, lean)
    with TemporaryDirectory() as tmp:
        path = Path(tmp)
        for src in folder.glob("*.lean"):
            shutil.copyfile(src, path / src.name)

        def reject(message, name, edit, wanted):
            target = path / (name + ".lean")
            old = target.read_text()
            new = edit(old)
            check(new != old, message + " unchanged")
            target.write_text(new)
            try:
                with redirect_stdout(StringIO()):
                    read(tiles, path, lean)
            except ValueError as error:
                check(any(t in str(error) for t in wanted), message + " unexpected failure " + str(error))
                print("Rejected", message)
            else:
                raise ValueError("accepted " + message)
            finally:
                target.write_text(old)

        reject("a sign bit of a trial", "RecordB01", lambda t: flip(t, 5, 0), ["coefficients"])
        reject("a scalar atom weight", "RecordB01", lambda t: flip(t, 4, 0),
               ["coefficients", "nonzero inactive atom"])
        reject("a signed matrix weight", "RecordT01", lambda t: flip(t, 4, 126),
               ["coefficients", "invalid sign"])
        reject("an out-of-range matrix sign", "RecordU01", lambda t: flip(t, 4, 127),
               ["invalid sign"])
        reject("a permuted atom index", "TileIndex", lambda t: t.replace(".B01 => 0", ".B01 => 1"),
               ["index drift"])
        reject("a permuted visit", "TileItinerary",
               lambda t: re.sub(r"\[(r\w+),(r\w+),", r"[\2,\1,", t, count=1),
               ["different slab lists"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tiles", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--lean", type=Path, default=Path(__file__).resolve().parents[1] / "CQC")
    args = parser.parse_args()
    controls(args.tiles, args.out, args.lean)

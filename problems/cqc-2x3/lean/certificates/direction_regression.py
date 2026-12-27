"""Check the ordered disk input reader on small partitions and damaged data."""
import gzip
import json
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from direction_table import cells, collect, source
from record_replay import require


def rejected(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise ValueError("invalid input accepted")


def main():
    require(cells("p 1 A\n") == (1, 0), "one leaf")
    require(cells("x\np 1 A\nz\np 1 E\np 2 E\n") == (3, 2), "mixed cuts")
    bad = ["x\np 1 E\n", "p 1 E\np 1 A\n", "p 0 A\n", "p 2 P -4 A\n",
           "y\np 1 E\np 1 A\n", "p 2 N 0 1", "", "p 1 G 0 -1 1\n",
           "u\n"*45+"p 1 A\n"*46, "p 1 F 0 0 0 0 0 0 0 0 0 S\n"]
    for text in bad:
        rejected(cells, text)
    with TemporaryDirectory() as folder:
        f = Path(folder)/"small.json.gz"
        tags = ["rB01_0001", "rT01_0001"]
        a = ["B01_0001", 0, "plain", "p 1 E\n"]
        b = ["B01_0001", 1, "tight", "p 2 A\n"]
        t = ["T01_0001", 1, "plain", "p 3 E\n"]

        def parse(data):
            f.write_bytes(gzip.compress(json.dumps(data).encode()))
            return collect([f], tags)

        ordered = parse([t, a, b])
        require(ordered == [((True, b[3]), (False, a[3])), ((False, t[3]), None)], "order")
        _, readback = source(ordered)
        require(readback == "true\np 2 A\nfalse\np 1 E\nfalse\np 3 E\nnone\n", "stream")
        errors = [[a, t], [a, b, t, t], [a, b, t, [t[0], 0, *t[2:]]],
                  [a, b, [t[0], True, *t[2:]]], [a, b, [t[0], 1, "tightest", t[3]]]]
        for data in errors:
            rejected(parse, data)
    print("Checked both tree shapes and both record types. Rejected 15 damaged inputs.")


if __name__ == "__main__":
    main()

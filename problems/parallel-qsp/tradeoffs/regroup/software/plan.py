"""Build conservative alternatives to a packet layout, preserving its inventory."""
import argparse
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
import json

from packet_io import problem, read, require


def mix(rows):
    """Average two integer count rows whenever a nontrivial lattice step fits."""
    d = len(rows)
    while True:
        for i, j in combinations(range(d), 2):
            diff = [a-b for a, b in zip(rows[i], rows[j], strict=True)]
            g = gcd(*diff)
            if g > 1:
                delta = [(x//g)*(g//2) for x in diff]
                rows[i] = [a-x for a, x in zip(rows[i], delta)]
                rows[j] = [a+x for a, x in zip(rows[j], delta)]
                break
        else:
            return rows


def plan(data):
    a, b, rows = problem(data)
    d, q = len(rows), len(rows[0])
    roots = [z for packet in rows for z in packet]
    counts = Counter(roots)
    types = sorted(counts)
    center = (types[0][0]+types[-1][0])/2
    width = max(abs(a-center), abs(b-center))
    if len(types) <= 2:
        # Every reconfiguration by prescribed group sizes is minimized.
        items = sorted(roots)
        packets = [items[i::d] for i in range(d)]
    elif (q % 2 == 0 and a <= center <= b and
          all(counts[2*center-x, h] == counts[x, h] and
              width**2 <= 2*((x-center)**2-h) for x, h in types)):
        # Every reflected pair has its maximum at the same center.
        pairs = []
        for x, h in types:
            if x > center:
                pairs.extend([(2*center-x, h), (x, h)]*counts[x, h])
        packets = [pairs[i:i+q] for i in range(0, len(pairs), q)]
    elif len(types) > 64:
        # Avoid a dense table on large alphabets.
        return data
    else:
        matrix = [[row.count(z) for z in types] for row in rows]
        packets = [[z for z, times in zip(types, row) for _ in range(times)]
                   for row in mix(matrix)]
    result = {"interval": data["interval"],
              "packets": [[[str(x), str(h)] for x, h in packet] for packet in packets]}
    _, _, output = problem(result)
    require(len(output) == d and Counter(z for row in output for z in row) == counts,
            "changed root inventory")
    return result


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("case")
    args.add_argument("output")
    config = args.parse_args()
    result = plan(read(config.case))
    with Path(config.output).open("x", encoding="utf-8") as f:
        json.dump(result, f, separators=(",", ":"), sort_keys=True)
        f.write("\n")


if __name__ == "__main__":
    main()

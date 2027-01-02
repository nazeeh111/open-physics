"""Deterministic inventories. Each positive height in quadratics is squared."""
from fractions import Fraction as Q


def small():
    return {"k": 4, "sites": [[-1, 3], ["2/3", 5]]}


def crossing():
    return {"k": 7, "quadratics": [
        ["3/5", 0, 57], ["4/7", "1/10000", 46], [0, "1/8", 1],
        ["-11/20", 0, 64], [-1, 0, 54]]}


def paired():
    items = [[0, 0, 28]]
    for x, count in [(Q(27, 50), 61), (Q(67, 100), 100), (Q(9, 20), 69), (Q(7, 20), 78)]:
        items.extend([[str(x), 0, count], [str(-x), 0, count]])
    return {"k": 9, "sites": items}


def rare():
    return {"k": 64, "sites": [[-1, 6], ["1/2049", 32762]]}


def comb_case():
    # Two left-end markers. Of every eight background sites, only the
    # first six have appreciable endpoint decay. Sorted cyclic assignment
    # leaves both marked packets poorly protected.
    items = [[-1, 0, 2]]
    for j in range(36*8):
        x = Q(1, 8)+Q(j, 20000)
        items.append([str(x), 10**16 if j % 8 >= 6 else 0, 1])
    return {"k": 8, "quadratics": items}


def huge():
    # Twelve complex backgrounds, mixed remainders and an odd total.
    q = 10**12
    items = [[-1, 0, 3], ["-999999999999999/1000000000000000", "1/1000000000000000000000000000000", 2]]
    for j in range(12):
        x = Q(3*j+4, 10*q)
        h = Q((j*j+3) % 13, 17)
        items.append([str(x), str(h), 2*q+j])
    return {"k": 24, "quadratics": items}


def graded(markers):
    # Both endpoint lists and all four balancing coordinates are active.
    sites = [[str(Q((-1)**i*(i+1), 10000)), str(Q((3*i+5) % 19, 23)), 39+i % 4]
             for i in range(24)]
    profile = (Q(99, 100), Q(199, 200), Q(999, 1000), Q(9, 10), Q(2, 3))
    for i in range(markers):
        x = profile[i % 5]
        sites += [[str(x), 0, 1], [str(-x+Q(i+1, 10**6)), 0, 1]]
    return {"k": 8, "quadratics": sites}


def purity():
    # Published purity filter with 128 reflected pairs.
    items = []
    for j in range(128):
        r = 4+Q(j, 128)
        b = Q(3, 5)*r if j % 2 else Q(0)
        for sign in (-1, 1):
            items.append([str(Q(1, 4)+sign*r), str(b), 1])
    return {"k": 2, "q": 128, "sites": items}


def mixed():
    items = []
    n = 1024
    for i in range(n):
        x = Q(7*(2*i+1-n), 8*n)+Q((37*i+5) % 13-6, 1000*n)
        h = Q(1+(17*i+11) % 53, 640) if i % 3 else Q(0)
        items.append([str(x), str(h), 1])
    return {"k": 8, "q": 128, "quadratics": items}


def cloud():
    n = 2**17
    items = []
    first = Q(2303731994540366169700984397, 2535301200456458802993406410752)
    for center, m in [(first, n-41), (-1, 33), (1, 8)]:
        length = min(m, 16)
        for j in range(length):
            x = center+Q(2*j+1-length, (n*length) << 12)
            y = Q(1+(17*j+9) % length, (n*length) << 14)
            items.append([str(x), str(y*y), (m+j)//length])
    return {"k": 2, "q": 65536, "quadratics": items}


CASES = {"small": small, "cross": crossing, "paired": paired, "rare": rare,
         "comb": comb_case, "graded14": lambda: graded(14), "graded18": lambda: graded(18),
         "huge": huge, "purity": purity, "cloud": cloud, "mixed": mixed}


if __name__ == "__main__":
    import argparse
    from packet_io import encode
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=CASES)
    print(encode(CASES[parser.parse_args().case]()))

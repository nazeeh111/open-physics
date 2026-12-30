"""Produce small exact input examples for family.py, in memory or on stdout."""
import argparse
import json

# Each hex mask gives row positions, with the low bit for row zero.
MASKS = ("38050010080021801100040804182301", "01007400300008100228010005c11059",
         "1a2008a02842906a0000400883404c5a", "00810500000912500205084001300008")


def label(x):
    return format(x, "07b")[::-1]


def word(r, s, h=1):
    # Integer numerator of phase (r+i*s)/h.
    out = {}
    for x in range(128):
        t = 0
        for j in range(7):
            if x >> j & 1:
                t ^= j+1
        if x == 0:
            out[label(x)] = [5*h, 0]
        if x.bit_count() == 4:
            b = -1 if t else 4
            z = [h+r*b, s*b]
            if z != [0, 0]:
                out[label(x)] = z
    return out


def flip(x):
    return {k.translate(str.maketrans("01", "10")): v for k, v in x.items()}


def example(name):
    if name == "four":
        return {"columns": [{label(j): 1 for j in range(128) if int(q, 16) >> j & 1}
                            for q in MASKS]}
    if name == "small":
        return {"columns": [{"0000": 1, "1111": 1},
                            {"0000": 1, "1111": 1, "0011": [0, "1/3"], "1100": [0, "1/3"]}]}
    if name == "steane":
        return {"columns": [word(1, 0)]}
    if name == "off-circle":
        return {"columns": [word(1, 1)]}
    if name == "axis":
        return {"columns": [word(0, 1)]}
    if name == "plane":
        x = word(3, 4, 5)
        return {"columns": [x, flip(x)]}
    if name == "rotated":
        x = word(3, 4, 5)
        return {"columns": [{**x, **{j: [2*a-3*b, 3*a+2*b]
                                      for j, (a, b) in flip(x).items()}}]}
    raise ValueError(name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("name", choices=("four", "small", "steane", "off-circle",
                                         "axis", "plane", "rotated"))
    args = parser.parse_args()
    print(json.dumps(example(args.name), separators=(",", ":")))

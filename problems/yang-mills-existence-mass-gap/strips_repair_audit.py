"""Independent exact checks of cubical rounding and weighted-walk estimates."""
from collections import Counter
from itertools import product
from random import Random

rng = Random(915773)
origin = (0, 0, 0, 0)
shape = (7, 8, 9, 10)


def move(x, i, d=1):
    y = list(x)
    y[i] = (x[i] + d) % shape[i]
    return tuple(y)


def add(out, key, weight, mod):
    out[key] = (out[key] + weight) % mod
    if not out[key]:
        del out[key]


def face(out, x, i, j, weight, mod):
    assert i != j
    if i > j:
        i, j, weight = j, i, -weight
    add(out, (x, i, j), weight, mod)


def boundary(chain, mod):
    out = Counter()
    for (x, i, j), w in chain.items():
        for y, k, v in ((x, i, w), (move(x, j), i, -w),
                        (x, j, -w), (move(x, i), j, w)):
            add(out, (y, k), v, mod)
    return out


def shifts():
    out = []
    for n in shape:
        start = rng.randrange(n)
        sizes = [2] * (n // 2)
        sizes[-1] += n % 2
        rng.shuffle(sizes)
        delta = {}
        for size in sizes:
            for step in range(size):
                delta[(start + step) % n] = step
            start += size
        out.append(delta)
    return out


def project(face_chain, data, mod):
    projected = Counter()
    side = lambda x, i: 1 + data[i][x[i]] - data[i][(x[i]+1) % shape[i]]
    for (x, i, j), w in face_chain.items():
        y = x
        for k in range(4):
            y = move(y, k, -data[k][y[k]])
        for a, b in product(range(side(x, i)), range(side(x, j))):
            face(projected, move(move(y, i, a), j, b), i, j, w, mod)
    return projected


def sweep(current, data, mod):
    filling = Counter()
    for k in range(4):
        out = Counter()
        for (x, i), w in current.items():
            d = data[k][x[k]]
            y = move(x, k, -d)
            if i == k:
                length = 1 + d - data[k][(x[k]+1) % shape[k]]
                for a in range(length):
                    add(out, (move(y, i, a), i), w, mod)
            else:
                for a in range(d):
                    face(filling, move(y, k, a), k, i, w, mod)
                add(out, (y, i), w, mod)
        current = out
    return current, filling


def check():
    proj, winding, seam, nontriv = (0,)*4
    for mod, repetition in product((2, 3, 4, 5, 6, 9), range(60)):
        original = Counter()
        if repetition < 4:
            # A pair of parallel winding cycles cumulatively homologically trivial.
            i = repetition
            j = (i+1) % 4
            for a, b in product(range(shape[i]), range(3)):
                face(original, move(move(origin, i, a), j, b), i, j, 1, mod)
            winding += 1

        else:
            for _ in range(16):
                x = tuple(rng.randrange(n) for n in shape)
                i, j = rng.sample(range(4), 2)
                face(original, x, i, j, rng.randrange(1, mod), mod)
        data = shifts()
        source = boundary(original, mod)
        seam += any(x[i] == shape[i] - 1 for x, i in source)
        targets, filling = sweep(source, data, mod)
        straight = project(original, data, mod)
        assert boundary(straight, mod) == targets
        nontriv += targets != source
        for f, a in straight.items():
            add(filling, f, a, mod)
        assert boundary(filling, mod) == source
        proj += 1
    dyadic = 0
    for h, A, D in product((32, 64, 320, 640), (1, 2, 3, 5, 12, 17, 200),
                            (64, 512, 12345, 2**40)):
        # exact control with exp(hs/32) replaced by 2^(hs/32).
        total = 0
        for j in range(20):
            s = 2**j
            cutoff = 2**min(D.bit_length()+1, (h//32)*s)
            m = max((A-1)//s, D//cutoff)
            assert m*s < A or D >= m*cutoff
            total += 4*s*s*m
        assert total <= 8*A*A + 48*D/(2**(h//32))
        dyadic += 1
    assert nontriv > 300 and seam > 200
    print(f"{proj} cubical fillings, {winding} winding pairs, {seam} seam crossings")
    print(f"{nontriv} reject omitted sweeps, {dyadic} dyadic controls")


if __name__ == "__main__":
    check()

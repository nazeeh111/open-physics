"""Convert the checked pair probes to a stream of decimal integers."""


def encode(i, d):
    yield [i, len(d["gen"])]
    yield from d["gen"]
    yield d["tau"]
    yield [len(d["tests"])]
    for k, h, u in d["tests"]:
        assert (
            len(h) == 1024
            and k in ("A", "B", "C", "H")
            and all(len(v) == len(u[0]) for v in u)
        )
        yield (k, len(u), len(u[0]))
        yield h
        yield from u
    for k in ("diag", "neg"):
        yield [len(d[k])]
        yield from d[k]

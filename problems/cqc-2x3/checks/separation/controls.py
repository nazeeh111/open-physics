"""Small and degenerate tests for the exact separated-eigenvalue checks."""

import tempfile
from fractions import Fraction as F
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path


def load(name):
    spec = spec_from_file_location(name, Path(__file__).with_name(name + ".py"))
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def require(test, detail):
    if not test:
        raise ValueError(detail)


def reject(action, detail):
    try:
        action()
    except (ValueError, ArithmeticError) as error:
        require(detail in str(error), f"wrong rejection: {error}")
        return
    raise ValueError("unexpected acceptance " + detail)


def main():
    f = load("examples")

    def diag(seq):
        return f.block(len(seq), lambda i, j: (seq[i] if i == j else 0, 0))

    for a, r, bits in [([1, 0], 1, 0), ([0, 1, 1, 0], 2, 1), ([1] * 4, 4, 2)]:
        x = f.bounds(diag(a), sum(a), r)
        l, h = f.entropy(x)
        require(
            l <= bits <= h and h - l < F(1, 10**18), "exact dyadic and repeated roots"
        )
    reject(lambda: f.bounds(diag([3, -1]), 2, 2), "positivity")
    reject(lambda: f.bounds(diag([1, 0, 1]), 2, 3), "exact rank")
    reject(lambda: f.bounds(diag([1, 0, 1]), 1, 2), "trace")
    bad = diag([1, 1])
    bad[0][1] = (1, 2)
    reject(lambda: f.bounds(bad, 2, 2), "Hermitian")
    reject(lambda: f.neglog2(F(0)), "logarithm")
    reject(lambda: f.example(7), "parameter")
    b = load("boxes")
    a = b.polynomial(F(1, 8), 0, False)

    def test(p):
        return b.verify_box(p, F(2, 5), F(21, 50), F(1, 4), F(5, 16))

    require(test(a) == 2736, "positive box")
    reject(lambda: test(-a), "nonpositive")
    reject(lambda: test(a - 1000), "nonpositive")
    reject(lambda: test(b.Poly(1)), "degree")
    reject(
        lambda: b.verify_box(a, F(39, 100), F(2, 5), F(1, 4), F(5, 16)), "nonpositive"
    )
    v = load("verify")
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        v.extract(root)
        changed = root / "separation.tex"
        changed.write_bytes(changed.read_bytes() + b" ")
        v.MEMBERS["separation.tex"] = changed
        reject(lambda: v.extract(root / "copy"), "digest for separation.tex")
    print("Passed rank, repeated roots, entropy, sign, interval and archive tests.")


if __name__ == "__main__":
    main()

"""Small and degenerate tests for the exact marginal checks."""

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
    # A product pure on one register has zero entropy, including its zero modes.
    require(f.diag_entropy([0, 1, 0])[0] == 0, "pure entropy")
    require(f.diag_entropy([0, 1, 0])[1] <= F(f.STEPS, f.SCALE), "zero correction")
    g = f.diag_entropy([1, 1])
    require(g == f.diag_entropy([0, 1, 0, 1]), "padding changed entropy")
    require(F(".69314") < g[0] < g[1] < F(".69315"), "fair bit")
    state, den, *_ = f.model(4)
    reject(lambda: f.entropy(state, den, 5), "wrong rank")
    reject(lambda: f.entropy(state, den - 1, 4), "state check")
    reject(lambda: f.diag_entropy([-1, 3]), "negative eigenvalue")
    f.bases(3, 2)
    reject(lambda: f.bases(2, 2), "dimensions")
    # Equality of the first two coefficients has to survive multiplication
    # with the subtracted constant in the series for (h-1)/s.
    k = F(107, 500)
    c0 = 2 * (1 + k * k) / 3 - (1 - k) ** 2
    c1 = 2 * (1 + k * k) / 5 - (4 * k * k + (1 - k) ** 2) / 3 - 2 * k * (1 - k)
    require((c0, c1) == (F(59551, 750000), -F(694061, 3750000)), "low powers")
    require(c0 - 4 * k * k < 0 < c0, "omitted constant should reverse sign")
    p = load("operator_check")
    z = p.Poly({(0, 0, 1): 1})
    p.zero(z * z.conj() - 1, "conjugation")
    reject(lambda: p.zero(z * z - 1, "conjugation"), "conjugation")
    x = p.Poly({(1, 0, 0): 1})
    y = p.Poly({(0, 1, 0): 1})
    p.zero(x * x + y * y + (x + y) ** 2 - 3, "normalization")
    reject(lambda: p.zero(x * x + y * y + (x - y) ** 2 - 3, "cross term"), "cross term")
    v = load("verify")
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        v.extract(root)
        changed = root / "marginal.tex"
        changed.write_bytes(changed.read_bytes() + b" ")
        v.MEMBERS["marginal.tex"] = changed
        reject(lambda: v.extract(root / "copy"), "digest for marginal.tex")
    print(
        "Passed zero-mode, entropy, rejection, coefficient, polynomial and archive tests."
    )


if __name__ == "__main__":
    main()

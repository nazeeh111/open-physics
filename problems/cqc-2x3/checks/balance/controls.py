"""Small and degenerate tests for the exact balance checks."""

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
    b = load("bounds")
    reject(lambda: b.perturb(F(1, 10000)), "extra metric cost")
    reject(lambda: b.perturb(F(1, 250000)), "small-side separation")
    reject(lambda: b.perturb(F(0)), "probability band")
    reject(lambda: f.model(3), "example index")
    v = load("verify")
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        v.extract(root)
        changed = root / "balance.tex"
        changed.write_bytes(changed.read_bytes() + b" ")
        v.MEMBERS["balance.tex"] = changed
        reject(lambda: v.extract(root / "copy"), "digest for balance.tex")
    print("Passed zero-mode, entropy, rank, threshold and archive tests.")


if __name__ == "__main__":
    main()

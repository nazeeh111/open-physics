"""Regenerate and check the exact controls in controls.json."""

import argparse
import hashlib
import json
from fractions import Fraction as Q
from pathlib import Path

from collective import Block, Window, beta, enclosure


def cases():
    window = beta(4, 16)
    for n in (132, 260, 264, 1056, 8448):
        yield window, n, (97, 3)
        yield window, n, (98, 2)
        if n <= 260:
            yield window, n, (97, 2, 1)
    yield window, 132, (1, 1)
    yield window, 132, (1,)
    yield Window(3, (1, 2), Q(3, 2)), 10, (3, 2, 1)
    yield Window(4, (1, 1, 2), Q(7, 3)), 12, (3, 2, 2, 1)
    yield Window(3, (1, 1)), 46, (1, 1, 1)


def record(window, n, weights):
    spectrum = [Q(x, sum(weights)) for x in weights]
    block = Block(window, n)
    data = block.moments(spectrum)
    score = block.score(data.maximizing_shape)
    if abs(score) != data.max_abs_on_support:
        raise ArithmeticError("witness mismatch")
    places = 48 if weights == (1, 1) else 18
    values = {
        "mean": data.mean,
        "second": data.second,
        "variance": data.variance,
        "n_variance": n * data.variance,
        "derivative_variance": data.derivative_variance,
        "score_at_witness": score,
    }
    # Exact fractions are hashed in sorted field order, without decimal conversion.
    exact = "".join(
        f"{name}={v.numerator:x}/{v.denominator:x}\n" for name, v in sorted(values.items())
    )
    bounds = {name: enclosure(v, places) for name, v in values.items()}
    for name, v in values.items():
        lo, hi = map(Q, bounds[name])
        if not (lo <= v <= hi and hi - lo <= Q(1, 10**places)):
            raise ArithmeticError("decimal certificate mismatch")
    setup = (
        "--beta 4 16"
        if window == beta(4, 16)
        else "--window "
        + " ".join(map(str, (window.a, *window.gaps)))
        + f" --scale {window.scale}"
    )
    return {
        "args": f"moments {setup} --n {n} --spectrum "
        + " ".join(map(str, spectrum))
        + f" --digits {places}",
        "shapes": data.shapes,
        "absolute_maximizer_on_support": data.maximizing_shape,
        "bounds": bounds,
        "exact_sha256": hashlib.sha256(exact.encode("ascii")).hexdigest(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--emit", action="store_true", help="print the regenerated JSON")
    args = parser.parse_args()
    rows = [record(*case) for case in cases()]
    data = json.dumps(rows, indent=2, sort_keys=True) + "\n"
    if args.emit:
        print(data, end="")
    else:
        if (Path(__file__).resolve().parents[1] / "cases" / "controls.json").read_text(
            encoding="ascii"
        ) != data:
            raise SystemExit("controls.json mismatch")
        print(f"Verified {len(rows)} exact finite laws and decimal enclosures.")


if __name__ == "__main__":
    main()

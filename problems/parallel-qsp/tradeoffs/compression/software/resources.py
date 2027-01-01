"""Check five cost certificates and round their sufficient-count multipliers."""

from fractions import Fraction as F
from pathlib import Path

from check_balance import check, load, verify
from slack import verify as check_cap

CASES = Path(__file__).resolve().parents[1] / "cases"


def multiplier(t):
    # Enclose exp(t) for 0 <= t <= 1, with the remaining ratio <= 1/18.
    check(0 <= t <= 1, "log multiplier outside the table range")
    result = term = F(1)
    for j in range(1, 17):
        term *= t / j
        result += term
    return result, result + term * t / 17 * F(18, 17)


def main():
    for key in ("slopes", "contrast", "large", "slack", "window"):
        data = load(CASES / (key + ".json"))
        record = load(CASES / (key + "-proof.json"))
        if key in ("slack", "window"):
            cap = {"slack": 6, "window": 32767}[key]
            a, b = check_cap(data, cap, record)
        else:
            a, b, _ = verify(data, record)
        den = 2 ** record["log_bits"]
        lower = multiplier(F(4 * a, den))[0]
        upper = multiplier(F(4 * b, den))[1]
        val = round(10000 * lower)
        check(abs(val - 10000 * upper) < F(1, 2), "unresolved upper rounding")
        check(abs(val - 10000 * lower) < F(1, 2), "unresolved lower rounding")
        width = len(record["allocation"])
        depth = max(map(sum, record["allocation"]))
        print(f"{key}  width {width}  max degree {depth}  K^4 {val//10000}.{val%10000:04d}")


if __name__ == "__main__":
    main()

"""Rebuild the numerical certificate and check the directly compiled Lean log."""

import re
from pathlib import Path

from witness import B, N, U, W, accept, coordinate, den, edge, num

HERE = Path(__file__).resolve().parent


def check_log(src, log):
    names = re.findall(r"^theorem (\w+)", src, re.M)
    checks = re.findall(r"^#print axioms (\w+)", src, re.M)
    accept(names == checks and len(names) == len(set(names)) and names, "theorem coverage")
    accept(
        not re.search(
            r"\b(?:admit|sorry|axiom|unsafe|native_decide|nativeDecide|set_option)\b", src
        ),
        "unsupported command",
    )
    allow = {"propext", "Quot.sound", "Classical.choice"}
    for name, line in zip(names, log.splitlines(), strict=True):
        first = "'CopyBound." + name + "' "
        if line == first + "does not depend on any axioms":
            continue
        found = re.fullmatch(re.escape(first) + r"depends on axioms: \[([^\]]+)\]", line)
        accept(found and set(found[1].split(", ")) <= allow, "invalid dependency line " + name)
    accept("joint_exclusion" in names and "quantum_worst" in names, "missing endpoint")
    return len(names)


def field(src, k):
    result = re.search(rf"^def {k} : ℕ := (\d+)$", src, re.M)
    accept(result, "missing scalar " + k)
    return int(result[1])


def records(src, k):
    a = src.index("def " + k + " :")
    rows = src[a : src.index("\n\n", a)]
    result = []
    for i, values in re.findall(r"\| (\d+) => ⟨([0-9, ]+)⟩", rows):
        accept(int(i) == len(result), "row order")
        result.append(tuple(int(x.strip()) for x in values.split(",")))
    return result


def check_data(src):
    accept(field(src, "riskDen") > 0, "zero denominator")
    accept(field(src, "copies") == N and field(src, "unitScale") == U, "test dimensions")
    t = field(src, "depth")
    accept(t == 1792, "recursion depth")
    P = records(src, "sites")
    E = records(src, "edges")
    accept(len(P) == 17 and len(E) == 16, "table lengths")
    coords = [coordinate(i) for i in range(17)]
    accept(P == [(x, B - x, W[i]) for i, x in enumerate(coords)], "witness mismatch")
    accept(all(0 < x < B and w > 0 for x, _, w in P), "parameter or weight outside domain")
    accept(all(a < b for a, b in zip(coords, coords[1:])), "rate order")
    gap = min(num(b) - num(a) for a, b in zip(coords, coords[1:]))
    accept(50 * gap > den(), "target gap")
    lower = 0
    for i, (j, *rest) in enumerate(E):
        a, b, c, d, score = edge(i, t, j, coords)
        accept(rest == [a, b, c, d], "edge certificate " + str(i))
        lower += score
    accept(
        lower * field(src, "riskDen") == field(src, "riskNum") * U**2 * sum(W), "wrong total"
    )
    accept(lower * 10**15 > 50003882227605 * U**2 * sum(W), "margin")
    return lower


def negative_tests(src, log):
    count = 0
    for s, l in (
        (src, log + "\nextra"),
        (src, log.replace("propext", "extra", 1)),
        (src + "\n#print axioms classical_exclusion", log),
        (src + "\naxiom extra : False\n", log),
    ):
        try:
            check_log(s, l)
        except ValueError:
            count += 1
        else:
            raise ValueError("invalid log or source accepted")
    for value in (N, U, W[0], records(src, "edges")[3][2], field(src, "riskNum")):
        try:
            check_data(src.replace(str(value), str(value + 1)))
        except ValueError:
            count += 1
        else:
            raise ValueError("invalid numerical data accepted")
    zero = re.sub(r"^(def risk(?:Den|Num) : ℕ := )\d+$", r"\g<1>0", src, flags=re.M)
    try:
        check_data(zero)
    except ValueError:
        count += 1
    else:
        raise ValueError("zero divided by zero accepted")
    return count


if __name__ == "__main__":
    code = (HERE / "CopyBound.lean").read_text()
    logfile = (HERE / "CopyBound.log").read_text()
    print("Theorem dependencies", check_log(code, logfile))
    total = check_data(code)
    print("Unnormalized integer", total)
    print("Denominator", U**2 * sum(W))
    print("Worst error above 0.050003882227605")
    print("Intentional corruptions rejected", negative_tests(code, logfile))

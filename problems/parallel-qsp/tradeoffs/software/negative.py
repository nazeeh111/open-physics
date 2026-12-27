"""Tamper, boundary and error-handling tests for the public checkers. No NumPy."""
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory
import check
from check import load, insist
import walk_check
import confidence

ROOT = Path(__file__).resolve().parent.parent
count = 0


def reject(callback, reason):
    global count
    try:
        callback()
    except ValueError as exc:
        if reason not in str(exc):
            raise ValueError(f"expected {reason}, got {exc}") from exc
        count += 1
        return
    raise ValueError("unexpected acceptance for "+reason)


def mutate(what, keys, value):
    out = deepcopy(what)
    x = out
    for key in keys[:-1]:
        x = x[key]
    x[keys[-1]] = value
    return out


def main():
    base = ROOT/"results/edge-2-4"
    inp, direct, alt, effects = (load(base/(m+".json")) for m in
                                  ("input", "exact", "carrier", "effects"))
    walk = load(base/"effects.walk.json")
    insist(check.verify(inp, direct)["optimal"], "exact witness optimum")
    check.verify(inp, alt)
    check.verify(inp, effects)
    walk_check.verify(inp, effects, walk)

    def broken(c, path, replacement, err):
        reject(lambda: check.verify(inp, mutate(c, path, replacement)), err)
    broken(direct, ["polynomial", 2], 17, "exact target mismatch")
    broken(direct, ["polynomial", 0], .125, "nonrational")
    broken(direct, ["exhaustive"], 1, "invalid search flag")
    broken(direct, ["roots", 0, "multiplicity"], 1, "parity")
    broken(direct, ["roots", 0, "upper", 0, 2], -1, "nonintegral disk")
    broken(alt, ["roots", 0, "upper", 0, 2], 0, "uncertified disk radius")
    broken(alt, ["roots", 0, "upper", 1], alt["roots"][0]["upper"][0],
           "overlapping root disks")
    broken(direct, ["bins", direct["choice"], 0, 0],
           direct["bins"][direct["choice"]][0][1], "missing or repeated root")
    broken(direct, ["bins", direct["choice"], 0], list(range(5)), "size cap")
    broken(direct, ["target_norm", 1], "1", "missing child")
    broken(direct, ["response_norm", 1], "00", "invalid split")
    broken(direct, ["response_norm", 0], "1001/1000", "invalid norm witness")
    broken(direct, ["compiled", "tolerance"], "1/100", "unapproved tolerance")
    broken(direct, ["compiled", "amplitude"], 2, "compiled residual")
    broken(direct, ["compiled", "factors", 0, "real"], [2], "compiled response overflows")
    broken(direct, ["compiled", "factors", 0, "imag"], [0, 0], "leading zero")
    broken(effects, ["bound"], 0, "range mismatch")
    broken(effects, ["rows", 0, "odd"], 2, "invalid carrier")
    broken(effects, ["rows", 0, "table"], [], "count table length")
    broken(effects, ["rows", 0, "trials"], 20, "too many local")
    broken(effects, ["rows", 0, "local", "bound"], "1/100000", "uncertified continuous")
    flipped = [-Q(y) for y in effects["rows"][0]["table"]]
    broken(effects, ["rows", 0, "table"], flipped, "calibration identity")
    squares = load(base/"squares.json")
    broken(squares, ["terms", 0, "factors"], [len(squares["factors"])], "invalid factor")
    broken(squares, ["bound"], 0, "signed weight")
    reject(lambda: check.verify(dict(inp, error=0), alt), "absolute bias")
    reject(lambda: check.verify(dict(inp, k=True), effects), "bad integer")
    reject(lambda: walk_check.verify(inp, effects, mutate(walk, ["gates"], [])), "missing circuit")
    reject(lambda: walk_check.verify(inp, effects,
                                     mutate(walk, ["gates", 0, "start"], [0, 0])), "integer ray")
    reject(lambda: walk_check.verify(inp, effects,
                                     mutate(walk, ["gates", 0, "rays"], [[1, 0]]*10)),
           "walk degree")
    bad = mutate(walk, ["gates", 0], dict(start=[1, 0], rays=[]))
    def gate_budget():
        bound = walk_check.verify(inp, effects, bad)["circuit_bias"]
        insist(bound <= Q(1, 1000), "circuit budget")
    reject(gate_budget, "circuit budget")
    with TemporaryDirectory() as t:
        p = Path(t)/"bad-input.json"
        for invalid, reason in [('{"q":1,"q":2}', "duplicate"),
                                ('{"x":NaN}', "invalid number"), ('[1.0]', "invalid number")]:
            p.write_text(invalid)
            reject(lambda: load(p), reason)
    record = load(ROOT/"statistics/edge-8-1.json")
    # A one-slot auxiliary batch does not obey the bound for powers >= 2.
    reject(lambda: confidence.certified(dict(record, k=3)), "bad integer")
    reject(lambda: confidence.certified(dict(record, failure=0)), "precision parameters")
    reject(lambda: confidence.certified(dict(record, chebyshev=[[0, 1], [1, 2]])), "Chebyshev")
    reject(lambda: confidence.certified(mutate(record, ["gap", "plus"], [0, 0])), "histogram")

    # Endpoints and a polynomial with an interior double zero.
    insist(check.enclosure([Q(1), Q(0), Q(-1)], [0, "100"]) == (1, 1), "interior maximum")
    insist(check.enclosure([Q(0), Q(0), Q(1)], [1, "0"]) == (1, 1), "endpoint")
    insist(check.enclosure([Q(1, 7)], [0, "0"]) == (Q(1, 7),)*2, "constant")
    for j in range(74):
        x = Q(71-j, 100)
        insist(confidence.at(j, x) == check.cheb(j, x), "doubling recurrence")
    print("rejected", count, "corruptions, boundary tests passed")


if __name__ == "__main__":
    main()

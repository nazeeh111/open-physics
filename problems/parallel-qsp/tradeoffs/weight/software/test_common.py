"""Adversarial and identity tests for the independent certificate reader."""

import json
from copy import deepcopy
from itertools import product

from common import solve
from verify import check


def need(ok, why):
    if not ok:
        raise ValueError(why)


def cases():
    cases = 0
    for roots, gamma in product(
        (
            ["-7/9", "7/9"],
            ["-1"],
            ["0", "0", "0"],
            ["-1", "-1", "1", "1"],
            ["-1", "0", "1"],
            ["-2", "-1/3", "1/5", "2", "6"],
        ),
        ("0", "9/16", "12", "1/500003"),
    ):
        obj = solve(roots, gamma, 24)
        low, high, verified = check(obj, roots, gamma)
        if roots == ["-7/9", "7/9"] and gamma == "9/16":
            need(low <= 64 <= high and verified, "quadratic")
        if roots == ["-1", "-1", "1", "1"]:
            need(low == high == 1, "exact square")
        cases += 1
    print("independent checks of complete instances", cases)


def reject():
    sample = solve([-1, 0, 0, 1], 12, 48)
    left = sample["witnesses"][0]["first"]
    need("lo" in left, "expected nonsquare instance")
    check(sample, [-1, 0, 0, 1], 12)
    attacks = [
        (["format"], "unknown"),
        (["summary", "cells"], True),
        (["summary", "gamma"], "13"),
        (["summary", "roots", 0], "0"),
        (["summary", "splits"], 5),
        (["summary", "selected"], -1),
        (["summary", "F", 0], "2"),
        (["summary", "unique"], not sample["summary"]["unique"]),
        (["summary", "optimal_cost"], ["1", "1"]),
        (["summary", "max_factor_above_optimum"], "0"),
        (["witnesses", 0, "G", 0], "6"),
        (["witnesses", 0, "first", "x"], 49),
        (["witnesses", 0, "first", "lo"], "100000"),
        (["witnesses", 0, "first", "hi"], "0"),
        (["witnesses", 0, "first", "y", 1], 24),
        (["witnesses", 0, "first", "y", 1], -1),
        (["witnesses", 0, "first", "y", 1], True),
        (["witnesses", 0, "first", "y"], left["y"][:-1]),
        (["witnesses", 1], sample["witnesses"][0]),
    ]
    for path, value in attacks:
        obj = deepcopy(sample)
        p = obj
        for k in path[:-1]:
            p = p[k]
        p[path[-1]] = value
        try:
            check(obj, [-1, 0, 0, 1], 12)
        except ValueError:
            continue
        raise ValueError(("accepted", path, value))
    square = solve([-1, -1, 1, 1], 80, 24)
    check(square, [-1, -1, 1, 1], 80)
    rounded = json.loads("0.99999999999999999999999")
    probes = [
        ("optimal_cost", ["1.0000000", "-1.0000000"]),
        ("optimal_cost", ["1.0000000", "-1000000.0000000"]),
        ("optimal_cost", ["1.0000000", rounded]),
        ("optimal_cost", [rounded, "1.0000000"]),
        ("optimal_cost", [True, True]),
        ("optimal_cost", ["1.0000000", True]),
        ("optimal_cost", ["1.0000000", 1]),
        ("optimal_cost", ["1.0000000", "1e0"]),
        ("optimal_cost", ["1.0000000", "0.9999999"]),
        ("optimal_cost", ["1.0000001", "1.0000001"]),
        ("max_factor_above_optimum", rounded),
        ("max_factor_above_optimum", True),
        ("max_factor_above_optimum", 1),
        ("max_factor_above_optimum", "0.9999999"),
        ("max_factor_above_optimum", "01.0000000"),
    ]
    for key, value in probes:
        obj = deepcopy(square)
        obj["summary"][key] = value
        try:
            check(obj, [-1, -1, 1, 1], 80)
        except ValueError:
            continue
        raise ArithmeticError(("accepted", key, value))
    print("altered certificates rejected", len(attacks) + len(probes))
    for args in (([-1, -1, 1, True], 80), ([-1, -1, 1, 1], 80.0)):
        try:
            check(square, *args)
        except ValueError:
            continue
        raise ArithmeticError(("invalid external data accepted", args))
    print("external inexact or boolean cases rejected", 2)


if __name__ == "__main__":
    cases()
    reject()

"""Adapters for the independent certificate readers.

No backend is allowed to certify itself by declaring a success status.
"""

from fractions import Fraction as Q

import check
import routing
import trials
from check import insist, rational
from routing import APPROX


def build(target, pool, method, options, previous, steps, save):
    """Only resume a checked frontier. Other methods publish once at the end."""
    k, q = target["k"], target["q"]
    search = options["search"]
    if method == "triangle":
        from triangle import solve

        return solve(target, options["bits"], previous=previous, steps=steps, save=save)
    if method == "prices":
        from price_solve import Search

        solver = Search(target, options["bits"], previous, options["interval"])
        return solver.run(500 if steps is None else steps, save=save)
    if method == "polish":
        from polish_search import solve

        return solve(target, pool, options["bits"], previous, steps, save)
    insist(previous is None, "this method has no partial checkpoints")
    if method in ("rows", "cyclic"):
        from row_search import solve

        limit = options["row_limit"] if method == "rows" else None
        return solve(target, pool, options["bits"], limit)
    if method == "strip":
        from strip_solve import solve

        return solve(target, exhaustive=search and q > 1 and k * q <= 15)
    if method == "clusters":
        from cluster_solve import solve

        return solve(target, search=search and q > 1)
    if method == "three":
        from three import solve

        return solve(target, search=search and q > 1)
    if method == "matching":
        from pairing import build as match

        return match(target)
    exhaustive = search and min(k, q) > 1
    if method == "plan":
        from plan import propose

        direct = "matching" if q == 2 and len(target["coefficients"]) > 29 else "exact"
        candidates = {m: propose(target, m, exhaustive, None, 40) for m in (direct, "effects")}
        return dict(format="pqsp-program-1", candidates=candidates)
    if method in APPROX and exhaustive and k * q > 14:
        from direct import perturb

        specific = perturb(check.target(target)[2], k, q, rational(target["error"]), method)
        insist(len(specific) <= 29, "the changed response exceeds the 14-root search limit")
    from run import generate

    return generate(target, method if method in APPROX else "exact", exhaustive=exhaustive)


def family(target, proof, method):
    """Verify the changed polynomial itself, without reconstructing the proposal."""
    if "generation" in proof:
        tag = proof["generation"]
        name = "exact" if method == "direct" else method
        insist(type(tag) is dict and tag.get("method") == name, "conflicting generation method")
        if "exhaustive" in tag and "exhaustive" in proof:
            insist(tag["exhaustive"] is proof["exhaustive"], "conflicting search flags")
    if method not in APPROX:
        return
    k, q, p = check.target(target)
    n = 2 * k * q
    response = check.polynomial(proof["polynomial"], n)
    insist(max(len(response), len(p)) == n + 1, "wrong carrier degree")
    alpha = rational(target.get("error", 0)) / 4
    insist(alpha > 0, "approximation requires positive tolerance")
    correction = check.target(
        dict(k=k, q=q, basis="chebyshev", coefficients=[2 * alpha] + [0] * (n - 1) + [alpha])
    )[2]
    diff = check.plus(check.plus(p, correction), [-v for v in response])
    if method == "carrier":
        insist(not any(diff), "not the stated carrier response")
    else:
        insist(0 < check.cosine_bound(diff) <= alpha / 2, "invalid mesh correction")


def product(target, proof, method, params, normalize):
    """Keep normalized algebraic cost separate from the compiled multiplier."""
    variant = method if method in APPROX else "exact"
    insist(
        proof["kind"] == "product" and proof["variant"] == variant, "different product method"
    )
    insist(("dual" in proof) == (method == "matching"), "matching certificate type mismatch")
    family(target, proof, method)
    obj = check.verify(target, proof)
    chosen = obj["normalized_sq"]
    forced = min(target["k"], target["q"]) == 1
    exact = forced or obj.get("optimal", False) or chosen[1] == 1
    ratio = obj.get("ratio_sq")
    if method == "matching":
        import pair_check

        match = pair_check.verify(target, proof)
        ratio = match["ratio_squared"]
        exact = exact or ratio == 1
        lower = match["normalized_K2"][0]
    elif ratio is not None:
        lower = max(1, chosen[0] / ratio)
    else:
        lower = 1
    out = dict(
        complete=exact or ratio is not None,
        exact_choice=exact,
        chosen=trials.costs(chosen),
        choice=obj["choice"],
        partitions=obj.get("partitions"),
        criterion="matching prices" if method == "matching" else "root enclosures",
        scope="modified response" if obj["optimality_for"] == "response" else "original target",
        budget=trials.compiled(target, obj, params, normalize),
        alternatives={
            name: trials.bounds(
                [v[0] / obj["response_norm"][1], v[1] / obj["response_norm"][0]]
            )
            for name, v in obj["alternatives"].items()
        },
    )
    out["minimum"] = trials.costs(chosen if exact else (lower, chosen[1]))
    if ratio is not None:
        out["squared_ratio_upper"] = trials.rounded(1 if exact else ratio)
    return out


def menu(target, proof, params):
    import plan_check

    variants = proof["candidates"]
    direct = "matching" if "matching" in variants else "exact"
    for name, entry in variants.items():
        family(target, entry["certificate"], name)
    chosen, reports = plan_check.verify(target, proof, *params, (direct, "effects"))
    insist(chosen is not None, "no program meets this error budget")
    # A plan's allocation test always concerns the direct arm of the menu.
    # Selection of a different estimator is no claim of optimal factorization.
    direct_report = product(
        target,
        variants[direct]["certificate"],
        "direct" if direct == "exact" else direct,
        params,
        False,
    )
    return dict(
        complete=direct_report["complete"],
        exact_choice=direct_report["exact_choice"],
        scope=f"allocation in the {direct} program",
        criterion=direct_report["criterion"],
        chosen=direct_report["chosen"],
        minimum=direct_report["minimum"],
        budget=dict(
            kind="menu",
            selected=chosen,
            reports=reports,
            fingerprint=plan_check.fingerprint(variants[chosen]),
        ),
    )


def count_report(target, pool, proof, method, options, params):
    bits = options["bits"]
    insist(
        type(proof.get("bits")) is int and proof["bits"] == bits, "different proof precision"
    )
    if method == "polish":
        from polish_check import verify

        return verify(target, pool, proof, bits, params)
    if method == "triangle":
        import triangle_check

        if proof.get("format") != triangle_check.FORMAT:
            from triangle import validate

            validate(target, proof, bits)
            return dict(
                complete=False,
                exact_choice=False,
                criterion="walk checkpoint",
                pending=True,
                vertices=proof["vertices"],
            )
        report = triangle_check.verify(target, proof, bits=bits)
        extra = dict(checks=report["checks"], row_norms=report["row_norms"])
    elif method == "prices":
        import price_check

        insist(proof["interval"] is options["interval"], "different interval mode")
        report = trials.pricing_data(price_check.verify(target, proof, bits=bits))
        extra = dict(nodes=report["nodes"], probe_tuples=report["probe_tuples"])
    elif method == "clusters":
        raise ValueError("use the separate cluster reader")
    else:
        import row_model

        limit = options["row_limit"] if method == "rows" else None
        report = row_model.verify(target, pool, proof, bits, limit)
        extra = dict(legal_rows=report["legal_rows"], parity_tests=report["parity_tests"])
    result = trials.logarithmic(report, target["k"], params, bits)
    result.update(
        extra,
        bits=bits,
        pending=method == "prices" and not report["complete"],
        row_order="pooled sites in order of first appearance",
    )
    return result


def witnesses(report, pool):
    """Reproduce rational lower probes. No claim of an exact maximizer."""
    if not report.get("rows"):
        return
    from peak import Peak

    b = report["log_K"]["denominator_power"]
    oracle = Peak(tuple(pool), b, squared=True)

    def witness(counts):
        lo, hi, x = oracle.row(counts)
        test_points = oracle.probes(counts)
        insist(x in test_points and -1 <= x <= 1, "invalid lower witness")
        return dict(lower_at=str(x), candidates=list(map(str, test_points)), log_norm=[lo, hi])

    slot = [witness(u["counts"]) for u in report["rows"]]
    for u, v in zip(slot, report["rows"], strict=True):
        insist(u["log_norm"] == list(v["log_norm"]), "inconsistent norm witness")
    report["probes"] = dict(denominator_power=b, full=witness(tuple(pool.values())), rows=slot)


def checked(target, pool, proof, method, options, params):
    insist(type(proof) is dict, "expected a certificate object")
    k, q = target["k"], target["q"]
    if method in routing.COUNT_MODES:
        return count_report(target, pool, proof, method, options, params)
    if method == "clusters":
        import cluster_check

        r = cluster_check.verify(target, proof)
        result = trials.logarithmic(trials.cluster_data(r, k, q), k, params)
        result.update(
            alternative_log_K={name: v["log_K"] for name, v in r["plans"].items()},
            legal_rare_tables=r.get("minimum", {}).get("rare_tables"),
            row_order="input sites",
        )
        return result
    if method == "strip":
        import sys

        import strip_check

        price = strip_check.verify(target, proof)
        limit = sys.get_int_max_str_digits()
        for entry in proof["allocations"].values():
            insist(
                not limit or all(len(x) <= limit for x in entry["squared"].split("/")),
                f"strip cost exceeds the {limit:,}-digit decimal conversion limit",
            )
        exact = price == 1 or q <= 2 or "partitions" in proof
        criterion = (
            "enumeration"
            if "partitions" in proof
            else "unit"
            if price == 1
            else "opposite pairing"
            if q == 2
            else "singletons"
            if q == 1
            else "endpoint comparison"
        )
        return dict(
            complete=exact,
            exact_choice=exact,
            criterion=criterion,
            choice=proof["choice"],
            chosen=trials.costs((price, price)),
            minimum=trials.costs((price if exact else 1, price)),
            partitions=proof.get("partitions"),
            budget=trials.ideal((price, price), 2 * q, params),
            rows=proof["allocations"][proof["choice"]]["rows"],
            row_order="zero-based indices into the native root list",
            alternatives={
                key: trials.bounds((entry["squared"], entry["squared"]))
                for key, entry in proof["allocations"].items()
            },
        )
    if method == "three":
        import three_check

        r = three_check.verify(target, proof)
        name = r["choice"]
        a, h = proof["allocations"][name]["squared"]
        unit = 1 << proof["bits"]
        chosen = Q(a, unit), Q(h, unit)
        exact = (
            q == 1
            or h == unit
            or r.get("tables") == 1
            or ("tables" in r and h <= proof["optimum"][0])
        )
        minimum = (
            chosen
            if exact
            else tuple(Q(x, unit) for x in proof["optimum"])
            if "tables" in r
            else (1, chosen[1])
        )
        return dict(
            complete=exact or "tables" in r,
            exact_choice=exact,
            criterion="count tables",
            choice=name,
            chosen=trials.costs(chosen),
            minimum=trials.costs(minimum),
            partitions=r.get("tables"),
            budget=trials.ideal(chosen, 2 * q, params),
            rows=proof["allocations"][name]["rows"],
            row_order="counts by decreasing multiplicity then location, padded to three",
            alternatives=r["squared"],
        )
    if method == "plan":
        return menu(target, proof, params)
    return product(target, proof, method, params, pool is not None)

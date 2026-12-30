"""Exercise the CLI, proof readers, resumability, and endpoint budgets.

With Python 3.12 run python3 -BSO tests.py. For the numerical proposals
run python3 -BO tests.py --generate with NumPy available.
"""

import json
import subprocess
import sys
from argparse import ArgumentParser
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from io import StringIO
from pathlib import Path
from tempfile import NamedTemporaryFile

import factor

BASE = factor.BASE
HERE = factor.HERE
E = HERE / "examples"
OUTPUT = None
EDGE = BASE / "results/edge-2-4/input.json"
PAIR = BASE / "rates/cases/pair.json"
SMALL = BASE / "strip/cases/sharp-4-2.json"
WAVE = BASE / "matching/wave-6/input.json"
END = BASE / "clusters/cases/endpoint.json"


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def call(*args, rc=0, why=None, human=False):
    out = StringIO()
    err = StringIO()
    with redirect_stdout(out), redirect_stderr(err):
        try:
            code = factor.main([*map(str, args), *([] if human else ["--json"])])
        except SystemExit as stop:
            code = stop.code
    result, problem = out.getvalue(), err.getvalue()
    require(code == rc, (args, code, rc, problem, result))
    if rc == 2:
        require(not result and why in problem, (args, problem, why))
        return
    require(not problem, (args, problem))
    return result if human else json.loads(result)


def file():
    # Obtain an unused name without a permanent test directory.
    with NamedTemporaryFile(prefix="pqsp-", suffix=".json", dir=OUTPUT) as handle:
        name = Path(handle.name)
    return name


def bad(*args, why):
    return call(*args, rc=2, why=why)


def reject(src, path, proof, mutation, why):
    before = path.read_bytes()
    corrupt = deepcopy(proof)
    mutation(corrupt)
    damaged = file()
    try:
        damaged.write_text(factor.encode(corrupt))
        evidence = damaged.read_bytes()
        bad("verify", src, damaged, why=why)
        bad("solve", src, damaged, "--resume", why=why)
        require(damaged.read_bytes() == evidence, "rewrote corrupt file")
        require(path.read_bytes() == before, "rewrote control file")
    finally:
        damaged.unlink(missing_ok=True)


def roundtrip(src, backend, *opts, rc=0, paused=False, extra=()):
    path = file()
    try:
        preview = call("inspect", src, *opts)
        require(preview["status"] == "preview" and preview["backend"] == backend, preview)
        if paused:
            first = call("solve", src, path, *opts, rc=3)
            before = path.read_bytes()
            require(first["pending"] and not first["exact_choice"], "unjustified exact claim")
            resumed = call("verify", src, path, rc=3)
            require(first | {"action": "Rechecked"} == resumed, "bad checkpoint")
            bad("solve", src, path, "--resume", "--bits", 49, why="below requested minimum")
            require(path.read_bytes() == before, "settings mismatch wrote data")
            answer = call("solve", src, path, "--resume", *extra, rc=rc)
            require(answer["action"] == "Saved and verified", answer)
        else:
            answer = call("solve", src, path, *opts, *extra, rc=rc)
        before = path.read_bytes()
        require(answer["backend"] == backend, answer["backend"])
        check = call("verify", src, path, *extra, rc=rc)
        again = call("solve", src, path, "--resume", *extra, rc=rc)
        require(
            answer | {"action": "Rechecked"} == check == again,
            "solve resume and verify disagree",
        )
        require(path.read_bytes() == before, "rewrote complete certificate")
        return answer, json.loads(before)
    finally:
        path.unlink(missing_ok=True)


def prove(src, backend, *opts, change=None, why=None):
    path = file()
    try:
        report = call("solve", src, path, "--backend", backend, *opts)
        require(report["backend"] == backend, report["backend"])
        before = path.read_bytes()
        bad("solve", src, path, why="destination exists")
        bad(
            "verify",
            src,
            path,
            "--backend",
            "plan" if backend != "plan" else "rows",
            why="different backend",
        )
        proof = json.loads(before)
        reject(
            src, path, proof, lambda x: x["request"].update(search=1), "invalid saved request"
        )
        reject(src, path, proof, lambda x: x["input"].update(q=0), "different input")
        if change is not None:
            reject(src, path, proof, lambda x: change(x["certificate"]), why)
        human = call("verify", src, path, human=True)
        require("Rechecked " + backend in human and "Ideal cyclic" in human, human)
        require(path.read_bytes() == before, "a failed request changed the file")
        native = file()
        try:
            native.write_text(factor.encode(proof["certificate"]))
            result = call("verify", src, native, "--native", "--backend", backend)
            require(result["chosen"] == report["chosen"], "native reader mismatch")
        finally:
            native.unlink(missing_ok=True)
        return report
    finally:
        path.unlink(missing_ok=True)


def smoke():
    path = file()
    src = E / "beta.json"
    args = [sys.executable, "-BSO", str(HERE / "factor.py")]
    try:
        for cmd in ("solve", "verify"):
            result = subprocess.run(
                [*args, cmd, str(src), str(path), "--eta", "1/100", "--exact", "--probes"],
                text=True,
                capture_output=True,
            )
            require(result.returncode == 0 and not result.stderr, result.stderr)
            require("24663927 independent" in result.stdout, result.stdout)
            require("Rational lower witnesses" in result.stdout, result.stdout)
        reject = call("verify", src, path, "--eta", "1/20", "--tail", "1/100")
        require(len(reject["notices"]) == 2, "missing policy changes")
        bad("solve", src, path, "--resume", "--eta", "1/20", why="different solve settings")
        old = path.read_bytes()
        bad("verify", E / "separated.json", path, why="different input")
        alias = file()
        try:
            alias.symlink_to(path)
            bad("solve", src, alias, "--resume", why="separate regular file")
        finally:
            alias.unlink(missing_ok=True)
        require(path.read_bytes() == old, "unsafe overwrite")
    finally:
        path.unlink(missing_ok=True)
    print("Two fresh interpreters and safe reuse passed.")


def counts():
    for src, name in (("quota", "triangle"), ("slack", "prices")):
        out, _ = roundtrip(
            E / (src + ".json"), name, "--steps", 0, "--exact", paused=True, extra=("--probes",)
        )
        require(out["exact_choice"] and out["probes"]["rows"], src)
        for row in [out["probes"]["full"], *out["probes"]["rows"]]:
            require(row["lower_at"] in row["candidates"], "missing witness")
    r, _ = roundtrip(
        E / "separated.json", "triangle", "--eta", "1/100", "--bits", 96, "--exact"
    )
    require(r["budget"]["range_runs"] == "47952481125737384419328", "rounded trials")
    about, _ = roundtrip(E / "near.json", "triangle", "--exact", rc=4)
    precise, _ = roundtrip(E / "near.json", "triangle", "--bits", 96, "--exact")
    require(about["status"] == "bounded" and precise["chosen"]["K"] == ["1", "1"], "near tie")
    require(not about["exact_choice"] and precise["exact_choice"], "exact classification")
    for bits, code in ((48, 4), (96, 0)):
        result, _ = roundtrip(E / "degrees.json", "prices", "--bits", bits, "--exact", rc=code)
        require([sum(v["counts"]) for v in result["rows"]] == [0, 1, 2], "prescribed degrees")
    rounded, _ = roundtrip(E / "slack.json", "prices", "--interval", "--search")
    require(rounded["complete"] and rounded["spare_capacity"] == 2, "interval")
    r, doc = roundtrip(E / "window.json", "rows", "--exact", extra=("--probes",))
    require(r["criterion"] == "support" and r["legal_rows"] == 6, "row support")
    baseline, _ = roundtrip(
        E / "window.json", "cyclic", "--backend", "cyclic", "--search", rc=4
    )
    require(Q(baseline["chosen"]["K"][0]) > 2000 * Q(r["chosen"]["K"][1]), "cyclic comparison")
    r, _ = roundtrip(E / "parity.json", "rows", "--search")
    require(r["parity_tests"] and r["complete"], "parity")
    huge, _ = roundtrip(E / "wide.json", "rows", "--exact")
    require(huge["legal_rows"] == 6 and huge["k"] == huge["q"] == 10**128, "huge width")
    require(len(huge["rows"]) <= 6 and "e+" in huge["budget"]["copies"], "expanded output")
    print(
        "Paused searches, exact and interval classifications, spare capacity and compressed width passed."
    )
    prove(
        E / "window.json",
        "rows",
        change=lambda c: c["dual"]["prices"].__setitem__(0, 10**100),
        why="price exceeds",
    )
    prove(
        E / "parity.json",
        "rows",
        change=lambda c: c["dual"]["cuts"][0].__setitem__(0, 0),
        why="invalid parity",
    )

    def replace(c):
        c["slots"] = doc["certificate"]["slots"]

    prove(E / "window.json", "cyclic", change=replace, why="wrong cyclic table")
    prove(E / "beta.json", "triangle", change=lambda c: c.update(vertices=[]), why="vertices")
    prove(
        E / "slack.json",
        "prices",
        change=lambda c: c.update(tree=["invalid"]),
        why="invalid node",
    )
    print(
        "Rejected corrupted row prices, parity cuts, cyclic tables, triangles and price trees."
    )


def specialized():
    r = prove(
        SMALL,
        "strip",
        "--search",
        change=lambda c: c.update(partitions=1),
        why="partition count",
    )
    require(r["partitions"] == 105 and Q(r["chosen"]["K"][0]) == Q(81, 16), "strip")
    r = prove(
        PAIR, "three", "--search", change=lambda c: c.update(tables=1), why="count of feasible"
    )
    opt, _ = roundtrip(PAIR, "triangle", "--exact")
    a, b = map(Q, r["minimum"]["K2"])
    c, d = map(Q, opt["chosen"]["K2"])
    require(r["partitions"] == 12 and max(a, c) <= min(b, d), "pair comparison")
    r = prove(
        END,
        "clusters",
        "--search",
        change=lambda c: c["witness"]["search"].pop(),
        why="incomplete search",
    )
    require(
        r["legal_rare_tables"] == 4 and r["amplitude_degree"] == 300000000, "cluster endpoint"
    )
    print(
        "Checked three specialist solvers, native records and a comparison with the triangle."
    )


def malformed():
    p = file()
    d = file()
    try:
        for bad_data, why in [
            ("null", "expected k and q"),
            ('{"k":2,"k":2,"q":1}', "duplicate"),
            ('{"k":true,"q":1,"sites":[[0,2]]}', "bad integer"),
            ('{"k":2,"q":1,"sites":[[1,0.1,1]]}', "invalid number"),
            ('{"k":2,"q":1,"sites":[[1,2]],"roots":[[0,1]]}', "use coefficients"),
            ('{"k":2,"q":1,"sites":[[1,3]]}', "insufficient capacity"),
            ('{"k":2,"q":1,"sites":[[1,1]],"radius":0}', "no allocation"),
            ('{"k":2,"q":1,"quadratics":[[1,-1,1]]}', "nonnegative"),
            ('{"k":2,"q":1,"sites":[[0,null,1]]}', "nonrational"),
            ('{"k":2,"q":2,"sites":[[0,-1,1],[0,1,2]],"radius":1}', "conjugate"),
            ('{"k":2,"q":1,"sites":[[1,1]],"degrees":[0,1],"radius":0}', "cannot combine"),
            ('{"k":2,"q":1,"coefficients":[1,0]}', "leading zero"),
            ('{"k":2,"q":1,"coefficients":[1],"error":"-1/4"}', "negative error"),
            ('{"k":2,"q":1,"coefficients":[1],"unrecognized":1}', "unknown coefficient"),
        ]:
            p.write_text(bad_data)
            bad("solve", p, d, why=why)
            require(not d.exists(), "invalid input published")
        x = E / "beta.json"
        d.write_text("{")
        bad("solve", x, d, "--resume", why="JSONDecodeError")
        require(d.read_text() == "{", "overwritten malformed record")
        d.write_text("null")
        bad("solve", x, d, "--resume", why="expected a factor record")
        bad("solve", x, x, why="separate regular file")
        bad("inspect", x, "--backend", "plan", why="provide coefficients")
        bad("inspect", x, "--backend", "strip", why="outside the vertical strip")
        bad("inspect", E / "slack.json", "--backend", "rows", why="too many legal")
        bad("inspect", E / "slack.json", "--backend", "triangle", why="at most three")
        bad("inspect", E / "window.json", "--backend", "prices", why="enforce the radius")
        bad("inspect", E / "degrees.json", "--backend", "cyclic", why="prescribed degrees")
        bad("inspect", x, "--tail", "1/25", why="invalid error")
        bad("inspect", x, "--interval", "--backend", "triangle", why="interval applies")
        bad("inspect", x, "--bits", 7, why="invalid saved request")
        bad("inspect", x, "--steps", -1, why="nonnegative solve")
        bad("inspect", x, "--backend", "direct", "--search", why="14-root")
        bad("inspect", EDGE, "--backend", "plan", "--probes", why="probes applies")
        bad("verify", x, d, "--native", why="named backend")
        p.write_text(factor.encode(dict(k=10**40, q=2, sites=[[j - 10, 1] for j in range(20)])))
        preview = call("inspect", p)
        require(preview["backend"] == "cyclic", "must not create 10^40 empty slots")
        p.write_text(
            factor.encode(dict(k=10**40, q=40, sites=[[j - 10, 1] for j in range(20)]))
        )
        single = call("inspect", p)
        require(single["backend"] == "cyclic", "one usable slot")
        p.write_text(
            factor.encode(dict(k=2, q=2, roots=[[0, "-1/2"], [-1, 0], [0, "1/2"], [1, 0]]))
        )
        preview = call("inspect", p)
        require(
            preview["inventory"] == [["0", "1/4", 2], ["-1", "0", 1], ["1", "0", 1]],
            "wrong pooling",
        )
        relabeled = json.loads((EDGE.parent / "mesh.json").read_text())
        relabeled["variant"] = "carrier"
        for why in ("conflicting generation method", "not the stated carrier response"):
            p.write_text(factor.encode(relabeled))
            bad("verify", EDGE, p, "--backend", "carrier", "--native", why=why)
            relabeled.pop("generation", None)
    finally:
        p.unlink(missing_ok=True)
        d.unlink(missing_ok=True)
    print("Errors, class labels and huge spare capacity checks passed.")


def proposals():
    for method in ("direct", "carrier", "mesh"):
        result = prove(
            EDGE, method, "--search", change=lambda c: c.update(choice="unknown"), why="unknown"
        )
        expected = "original target" if method == "direct" else "modified response"
        require(result["scope"] == expected, "wrong allocation scope")
    matched = prove(
        WAVE, "matching", change=lambda c: c["dual"].update(prices=[]), why="price vector"
    )
    require(matched["complete"], "missing degree-two prices")
    result = prove(
        EDGE,
        "plan",
        "--search",
        change=lambda c: c["candidates"].pop("effects"),
        why="missing candidate",
    )
    require(result["budget"]["selected"] == "effects", "menu selection")
    report, _ = roundtrip(
        EDGE,
        "plan",
        "--backend",
        "plan",
        "--search",
        "--eta",
        "3/100",
        "--delta",
        "1/100",
        "--tail",
        "1/100",
    )
    require(report["budget"]["reports"]["effects"]["shots"] == 26598, "policy mismatch")
    src = file()
    try:
        src.write_text(
            factor.encode(dict(k=2, q=2, roots=[["3/4", "1/4"], ["-1/2", 2], [0, 0], [-1, 0]]))
        )
        for method in ("direct", "matching"):
            r, _ = roundtrip(src, method, "--backend", method, "--search")
            require(r["budget"]["kind"] == "normalized-expansion", "unnormalized expansion")
    finally:
        src.unlink(missing_ok=True)
    print("Coefficient proposals, compiled scale, walk menu and external error passed.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true", help="also run the NumPy proposals")
    parser.add_argument(
        "--work", type=Path, help="existing directory for disposable test files"
    )
    options = parser.parse_args()
    OUTPUT = options.work
    smoke()
    malformed()
    counts()
    specialized()
    if options.generate:
        proposals()
    print("All CLI checks passed.")

"""Regenerate a comparison using the original solvers. One writer per folder.

The archived lift records for heat and other are read in place on replay.
Generation reruns them and checks the results against the originals. Runs
are resumable between cases and save no optimizer state in the evidence.
"""

from argparse import ArgumentParser
from copy import deepcopy
from fractions import Fraction as F
from os import link
from pathlib import Path
from tempfile import NamedTemporaryFile
from time import process_time_ns

from oddgap import proposal
from shared import PARAMS, cases, factor, lc, mate, need, orientation, same, sites

# isort: split
from lift_split import Run
from polish_check import verify
from polish_search import solve


def output(path, obj):
    raw = (factor.encode(obj) + "\n").encode()
    with NamedTemporaryFile(dir=path.parent, delete=False) as stream:
        temporary = Path(stream.name)
        try:
            stream.write(raw)
            stream.flush()
            need(temporary.read_bytes() == raw, "short write")
            link(temporary, path)
        finally:
            temporary.unlink(missing_ok=True)
    need(path.read_bytes() == raw, "failed publication")


def timed(fn):
    t = process_time_ns()
    result = fn()
    return result, process_time_ns() - t


def lift_record(doc, bits, theta, rounds):
    state = Run(doc, theta, bits)
    for _ in range(rounds):
        if lc.verify(doc, state.claim)["optimal"] or not state.step():
            break
    return state


def odd_witness(state, row):
    """Import a checked plan, adapt the group to its two active probes."""
    z = state.z
    a = state.peak(row)
    b = state.peak(mate(z, row))
    x, y = F(a[0][0]), F(b[0][0])
    result = proposal(z, x, y)
    if result is None:
        return None
    candidate, cover = result

    # If the fixed-probe minimizer is not the proposal, test it as well.
    # An incumbent can also be an exact tie with another minimizing row.
    def package(counts):
        u = state.peak(counts)[0]
        v = state.peak(mate(z, counts))[0]
        return state.claim | {
            "row": list(counts),
            "peaks": [state.whole[0], u, v],
            "rounds": 0,
            "cover": cover,
        }

    return package(row if same(z, row, candidate) else candidate)


def study(name, doc, bits, theta, path):
    z, data, pool = sites(doc)
    timers = {}
    raw, timers["polish_ns"] = timed(lambda: solve(data, pool, bits))
    _, timers["polish_check_ns"] = timed(lambda: verify(data, pool, raw, bits, PARAMS))
    row = orientation(z, raw["slots"])
    # Use the published number of bisections where an exact proof exists.
    rounds = lc.read(path.with_suffix(".proof.json"))["rounds"] if path else 0
    state, timers["lift_ns"] = timed(lambda: lift_record(doc, bits, theta, rounds))
    standard = deepcopy(state.claim)
    lv, timers["lift_check_ns"] = timed(lambda: lc.verify(doc, standard))
    out = {"polish": raw}
    if path:
        old = lc.read(path.with_suffix(".proof.json"))
        need(standard == old, f"regenerated lift proof differs for {name}")
    else:
        out["lift"] = standard
    if name.startswith(("skew-", "lattice-")) or name in ("discrepancy",):
        supplied, timers["adapt_ns"] = timed(lambda: odd_witness(state, row))
        if supplied is not None:
            out["adapted"] = supplied
            _, timers["adapt_check_ns"] = timed(lambda: lc.verify(doc, supplied))
    if name.startswith("odd-"):
        from cut import solve as certify

        out["adapted"], timers["cut_with_replay_ns"] = timed(lambda: certify(doc, raw))
        need(out["adapted"] is not None, "odd quota should certify")
    if name == "balanced-6":

        def run(seed):
            live = deepcopy(state)
            if seed:
                live.try_row(row)
            for _ in range(8):
                if lc.verify(doc, live.claim)["optimal"] or not live.step():
                    break
            return live.claim

        for label in ("cold", "warm"):
            proof, timers[label + "_ns"] = timed(lambda label=label: run(label == "warm"))
            out[label] = proof
            lc.verify(doc, proof)
    print(
        name,
        "lift",
        "exact" if lv["optimal"] else "interval",
        "same row",
        same(z, row, standard["row"]),
        "seconds",
        {k: round(v / 1e9, 4) for k, v in timers.items()},
        flush=True,
    )
    return out, timers


def generate(folder, selected=()):
    folder.mkdir(exist_ok=True)
    missing = set(selected)
    for name, doc, bits, theta, path in cases():
        if selected and name not in selected:
            continue
        missing.discard(name)
        result = folder / (name + ".json")
        times = folder / (name + ".time.json")
        if result.exists():
            from audit_lifts import check

            check(name, doc, bits, theta, path, lc.read(result))
            print(name, "verified and reused", flush=True)
            continue
        out, timers = study(name, doc, bits, theta, path)
        output(result, out)
        output(times, timers)
    need(not missing, f"unknown cases {missing}")


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("folder", type=Path)
    ap.add_argument("cases", nargs="*")
    opt = ap.parse_args()
    generate(opt.folder, opt.cases)

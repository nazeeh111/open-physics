"""Independent four-spin calculation and offline integrity checks. Python >= 3.10.

No project solver is imported. The HTML assembler is checked separately.
For a quick numerical cross-check without the release files, pass --science-only.
"""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import json
import math
from pathlib import Path
import re
import zipfile
import xml.etree.ElementTree as ET
import supplement
import scores

ROOT = Path(__file__).resolve().parents[1]
MODELS = ("screening", "criterion", "equilibrium", "domains", "hierarchy", "cooling",
          "patterns", "persistence", "sideinfo", "grid", "rectangles", "gauge",
          "witness", "formation", "bursts", "spins", "sector", "program", "incidence")
EXPERIMENTS = ("entropy", "layers", "stability", "address", "sideinfo",
               "compass", "triples", "witness", "arrival", "packing", "rectangles",
               "incidence", "contacts", "bends", "decoding", "bare", "switches", "sector")


def record(name):
    return json.loads((ROOT / "runs" / f"{name}.json").read_text(encoding="utf8"))


def require(test, reason):
    if not test:
        raise ValueError(reason)


def evolve(initial, jumps):
    """Poisson mixture of discrete stochastic steps, rate 12, duration 40."""
    # Maximum of twelve unit-rate local attempts. Include exact holding weights.
    matrix = []
    for i, changes in enumerate(jumps):
        changes = list(changes)
        stay = 12 - math.fsum(w for _, w in changes)
        require(stay >= -2e-14, "invalid probability row")
        matrix.append([(k, w/12) for k, w in changes + [(i, max(0.0, stay))]])
    prob = [float(i == initial) for i in range(len(jumps))]
    mean = 480
    weight = math.exp(-mean)
    distribution = [0.0] * len(prob)
    # The missing Poisson tail is bounded by exp(-480)*(480*e/1000)^1000.
    for m in range(1000):
        nxt = [0.0] * len(prob)
        for i, value in enumerate(prob):
            distribution[i] += weight*value
            for dest, transition in matrix[i]:
                nxt[dest] += transition*value
        prob = nxt
        weight *= mean/(m+1)
    require(abs(math.fsum(distribution)-1) < 2e-12, "probability leak")
    return distribution


def ring(beta_j):
    # Each X and Y flips one classical bit. Z does not change this population.
    energy = [sum(((x >> i) ^ (x >> ((i+1) % 4))) & 1 for i in range(4))/2
              for x in range(16)]
    jumps = [[(y, 2/(1+math.exp(beta_j*(energy[y]-energy[x]))))
              for y in (x ^ (1 << i) for i in range(4))] for x in range(16)]
    p0, p1 = evolve(0, jumps), evolve(15, jumps)
    # Read majority, ties to zero. Dephasing by the readout contributes a half.
    return math.fsum((p0 if i.bit_count() <= 2 else p1)[i] for i in range(16))/4


def tetrahedron(beta_j):
    # Two adjacent bits per spin. Products are XOR modulo the irrelevant phase.
    def word(s):
        return sum("IXZY".index(c) << (2*i) for i, c in enumerate(s))

    checks = list(map(word, ("IXXX", "XIYY", "YYIZ", "ZZZI")))
    recovery = list(map(word, ("IIII", "IYII", "ZIII", "ZYII",
                               "IXII", "IZII", "IIXI", "ZZII")))
    local = [a << (2*i) for i in range(4) for a in (1, 2, 3)]

    def anti(a, b):
        mask = ((a & (b >> 1)) ^ ((a >> 1) & b)) & 0x55
        return mask.bit_count() % 2

    def syndrome(a):
        return tuple(anti(a, c) for c in checks)

    group = {0}
    for c in checks:
        group |= {s ^ c for s in group}
    require(len(group) == 8 and all(sum(syndrome(a)) == 0 for a in group),
            "face checks must span three commuting Paulis")
    require(len({syndrome(c) for c in recovery}) == 8, "missing syndrome")
    # Cosets partition all physical errors into eight syndromes times four logicals.
    coset = [min(a ^ g for g in group) for a in range(256)]
    reps = sorted(set(coset))
    require(len(reps) == 32, "error quotient")
    index = {a: i for i, a in enumerate(reps)}
    jumps = []
    for a in reps:
        row = []
        for flip in local:
            b = coset[a ^ flip]
            diff = sum(syndrome(b))-sum(syndrome(a))
            row.append((index[b], 1/(1+math.exp(beta_j*diff/3))))
        jumps.append(row)
    prob = evolve(0, jumps)
    # For a Bell input the four logical Pauli outcomes are orthogonal.
    total = math.fsum(prob[index[coset[c]]] for c in recovery)
    best = math.fsum(max(prob[i] for i, a in enumerate(reps)
                         if syndrome(a) == syndrome(c)) for c in recovery)
    require(abs(total-best) < 1e-12, "a different correction scores higher")
    return total


def check_dephasing():
    """Check the code, upper bound and tie convention for independent phase noise."""
    from itertools import product
    from fractions import Fraction as Q
    from decimal import Decimal, localcontext
    # Rational parameters include noiseless and fully randomized sites and ties.
    examples = 0
    for n in range(1, 9):
        for params in [[Q(1,3)]*n, [Q((5*i+3) % 11,20) for i in range(n)],
                       [Q((7*i+10) % 11,20) for i in range(n)], [Q(1,2)]*n]:
            law = [math.prod(p if b else 1-p for p,b in zip(params,z))
                   for z in product([0,1],repeat=n)]
            pairs = list(zip(law[:len(law)//2],reversed(law)))
            require(len({a*b for a,b in pairs}) == 1, "complement product")
            sorted_mass = sum(sorted(law, reverse=True)[:len(pairs)])
            achieved = sum(max(a,b) for a,b in pairs)
            tv = sum(abs(a-b) for a,b in pairs)
            require(achieved == sorted_mass == (1+tv)/2, "phase correction")
            require(tv**2 <= 1-math.prod(4*p*(1-p) for p in params), "affinity bound")
            if n == 4 and len(set(params)) == 1:
                x = 1-2*params[0]
                require(achieved == Q(1,2)+(3*x-x**3)/4, "four-spin formula")
            examples += 1
    with localcontext() as ctx:
        ctx.prec = 60
        x = Decimal(-40).exp()
        ceiling = (3*x-x**3)/4
        require(ceiling < Decimal("3.19e-18"), "ring ceiling")
        print(f"{examples} exact pairing tests. Ring excess at t = 40 below 3.19E-18.")


def check_physics():
    observed = record("criterion")
    rows = observed["matched"]
    require(len(rows) == 16 and observed["cutoff"] == .001, "comparison grid")
    worst = 0.0
    for i, beta_j in enumerate((4, 8, 10, 12, 14, 16, 18, 20)):
        a, b = rows[2*i:2*i+2]
        for row, model in ((a, "ising"), (b, "tetra")):
            require(row["model"] == model and row["betaJ"] == beta_j, "order")
            require(row["rank"] == sum(t <= .001 for t in row["spectrum"]),
                    "cutoff rank")
        x, y = ring(beta_j), tetrahedron(beta_j)
        require(abs(4/(1+math.exp(beta_j))-a["gap"]) < 1e-12, "ring gap")
        require(a["erasure_witness"] <= .5+1e-12, "Ising erasure")
        worst = max(worst, abs(x-a["input_readout_at_40"]),
                    abs(y-b["input_readout_at_40"]))
        if beta_j == 16:
            require(abs(b["gap"]/a["gap"]-552.3) < .05, "rate ratio")
            print(f"beta J = 16, t = 40. Ring {x:.9f}, tetrahedron {y:.9f}.")
    require(worst < 2e-11, "direct evolution disagrees with archived scores")
    print(f"16 Bell overlaps recomputed. Maximum absolute discrepancy {worst:.2e}.")
    pins = record("pins")
    require(pins["states"] == 797 and pins["edges"] == 16*797, "pin graph")
    for side, rare, cost in pins["initial"]:
        require((rare, cost) == (24*side-144, 34*side+120), "pin formula")
    events = record("reversal")
    for key, field in [("simulated_fast", "fast_events"), ("simulated_slow", "slow_events"),
                       ("accepted_slow", "slow_changes"), ("direct_checks", "direct_checks")]:
        require(sum(r[field] for r in events["rows"]) == events[key], key)
    tests = [r for r in events["rows"] if r["group"] == "paired"]
    require(len(tests) == 15, "number of paired field runs")
    for r in tests:
        side = r["L"]
        require(r["samples"][0] == [0, side**2] and r["samples"][-1][0] == 192,
                "observation window")
        require(all(0 <= n <= side**2 for _, n in r["samples"]), "plane count")
        require((r["rare_sites"], r["pin_cost"]) == (24*side-144, 34*side+120),
                "enumerator and trajectory disagree")
    h = record("polymer")
    require(h["history"]["independent"] == h["history"]["histories"] == 512,
            "history expansion")
    q = h["thermal"]
    require(q["conditioned_columns"] == 2*q["choices"]*q["syndromes"] == 2048,
            "conditional preparation")
    require(q["errors"]["thermal"] < 1e-12 and q["reencode_error"] < 1e-12 and
            q["without_polar"] > .001 and q["lost_auxiliary_coherence"] > .001,
            "coherent preparation controls")
    print("Stored sheet counts and thermal preparation diagnostics agree.")


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def check_experiments():
    """Check provenance and recompute selected quantities independently."""
    for name in EXPERIMENTS:
        result = record(name)
        files = [name+".py"] + {"layers": ["layers.cpp"], "incidence": ["rectangles.py"], "bends": ["contacts.py"],
                              "decoding": ["decoding.cpp","contacts.py"],
                              "bare": ["decoding.py","decoding.cpp","contacts.py"]}.get(name, [])
        measured = {k: sha(ROOT/"experiments"/k) for k in files}
        stated = result["sources"] if name != "address" else {"address.py": result["source_sha256"]}
        require(stated == measured, "source drift in "+name)
    layers = record("layers")
    data = [r for r in layers["rows"] if r["group"] == "paired"]
    require(layers["paired_proposals"] == 774867738 and len(data) == 68, "slab protocols")
    for beta, control, field in ((.50,.7502,.0038),(.55,.8537,.7998)):
        group = [r for r in data if r["L"] == 48 and r["r"] == 12 and r["beta"] == beta]
        require(len(group) == 4 and len(set(r["seed"] for r in group)) == 4, "independent seeds")
        for i, expected in enumerate([control,field], 1):
            mean = sum(abs(r["frames"][-1][i][0]) for r in group)/(48**3*len(group))
            require(abs(mean-expected) <= .000051, "slab order")
    e = record("entropy")
    require(e["equilibrium_block"]["omit_boundary_residual"] > .25 and
            max(e[k]["stationarity_error"] for k in ("resolved","filtered")) < 1.e-9,
            "Gibbs stationarity and negative control")
    f = record("stability")["faults"]
    require(f["trials"] == 32 and f["minimum_slack"] >= -1.e-10
            and f["counting_once_violation"] > .49, "visits")
    info = record("sideinfo")
    require(len(info["disturbance"]) == 6 and
            max(r["weighted_op_over_scale"] for r in info["disturbance"]) < .255,
            "overlapping probes")
    cuts = {r["field"]:r for r in info["ising"] if r["L"] == 8}
    require(cuts[0]["sum_site_information"] > cuts[0]["twice_cut_weight"] == 16
            and cuts[.05]["sum_site_information"] < .337, "Ising cut")
    x = record("address")
    require(x["exact"]["enumerated_pairs"] == 279620 and x["exact"]["absolute_error"] == "0",
            "majority enumeration")
    # Condition on the initial majority. Resample each set of sites separately.
    def majority(m, q):
        def binom(n, p):
            return [math.comb(n,k)*p**k*(1-p)**(n-k) for k in range(n+1)]
        ans = 0.
        for i in range(m//2+1,m+1):
            first = binom(i,(1+q)/2)
            second = binom(m-i,(1-q)/2)
            ans += math.comb(m,i)*sum(mass*sum(second[max(0,m//2+1-u):])
                                      for u,mass in enumerate(first))
        return ans / 2**(m-1)
    for item in x["finite"]:
        b,m = item["b"],item["m"]
        require(item["lower90"] <= item["upper90"] and
                item["spins"] == 2**b+b*m and m%2 == 1 and (m-2)*b < 2**b <= m*b,
                "address size and ordering")
        if m > 103:
            continue
        q = math.exp(-.1/b**2)
        same = majority(m,q)
        for formula, ref in zip([q*same**b,q*majority(m,q*q)**(b/2)],item["example"][:2]):
            require(abs((1+3*formula)/4-ref) < 2.e-12, "posterior bracket")
    print(f"{len(EXPERIMENTS)} experiment input sets checked. Independent finite majority calculation passed.")


def check_extensions():
    physical = record("incidence")
    # Recount ordered orthogonal pairs via independent enumeration of X spaces.
    total = sum(4**(4-len({0,a,b,a^b}).bit_length()+1)
                for a in range(16) for b in range(16))
    require(physical["paths"]["lists"] == total == 6496, "four-qubit check lists")
    for test in physical["reductions"].values():
        a,b = test["original"],test["reduced"]
        require(a["k"] == b["k"] and b["total"] <= 6 and max(b["weight"]) <= 5,
                "qubit count and compiler constraints")
    for test in record("contacts")["runs"]:
        a = test["after"]
        rows = a["degree_histogram"]
        require(sum(n for x,z,n in rows) == a["qubits"] and
                sum((x+z)*n for x,z,n in rows) == sum(w*n for w,n in a["weights"]),
                "row and column incidence totals")
        require(a["k"] == 2 and a["max_weight"] <= 5 and a["max_degree"] <= 6,
                "direct construction")
        m = test["m"]
        f = [test["base"] * 6**(m-1-j) for j in range(m)]
        expected = 0 if test["uniform_sign"] is not None else 2**(m+1)*sum(f[::2])*sum(f[1::2])
        require(a["junctions"] == expected == sum(n for x,z,n in rows if x==z==3),
                "crossing count")
    bends = record("bends")["devices"]
    counts = [0,0]
    for name, d in bends.items():
        for q in ("X","Z"):
            m = d[q]
            size = 93 if name=="toric" else 57
            require(m["votes"]==size and m["tracks"]==(93 if size==93 else 5),
                    "number of independently checked lines")
            require(sum(x for k,x in m["counts"]) == m["votes"]*m["tracks"], "local words")
            for k,x in m["counts"]:
                require(k in (2,3) and len(m["example"][str(k)]["violations"]) == k, "turn")
                counts[k-2] += x
    require(counts == [19298,280], "bend totals")
    p = record("packing")["reduced"]
    require(sum(k*n for k,n in p["occupancy_histogram"]) == 16*p["squares"] and
            sum(n for _,n in p["occupancy_histogram"]) == p["occupied_sites"], "packing")
    for grid in record("rectangles")["grids"]:
        require(grid["qubits"]-grid["independent_z"]-grid["independent_x"]
                == grid["logical_qubits"] == (82 if grid["broken"] else 2),
                "nested-code control")
    switch = record("switches")
    require(switch["pairs"] == 31**2 and switch["triples"] == 31**3 and
            switch["failures_of_direct_propagation"] == 5100 and
            switch["verified_witness_pairs"] == 14880, "local switch control")
    g = record("sector")["geometry"]
    require(g["hidden_region_tests"] == 12*(2**16-1) and
            [a["min_cut_by_area"][a["side"]**2//2] for a in g["rows"]] == [8,8,12],
            "projected area tests")
    require(len(record("triples")["cases"]) == 8 and len(record("compass")["calibration"]) == 2,
            "four-spin comparisons")
    w = record("witness")
    require(w["gibbs_and_marginal_residual"] < w["tolerance"] and len(w["branches"]) == 16,
            "witness decomposition")
    require(all(a["min_slack"] >= -1.e-10 for a in record("arrival")["windows"]),
            "timed arrivals")
    transcript = record("supplement")
    require(transcript["sources"] == supplement.digests() and
            set(transcript["outputs"]) == set(supplement.CHECKS)
            and all(transcript["outputs"].values()), "finite checks")
    print(len(supplement.CHECKS),"finite check transcripts and supporting sources matched.")


def check_records():
    check_experiments()
    check_extensions()
    scores.report()
    receipt = record("replay")
    replay = receipt["records"]
    sources = receipt["sources"]
    require(sources["driver"] == sha(ROOT/"tests"/"replay.py")
            and sources["runner"] == sha(ROOT/"run"), "replay driver or launcher drift")
    require(sources["inputs"] == {p.name:sha(p) for p in (ROOT/"src").iterdir()
                                   if p.suffix in (".py",".cpp")}, "model source drift")
    stages = {p.stem for p in (ROOT / "src").glob("*.py")}
    require(set(replay) == stages and len(stages) >= 26, "incomplete replay")
    for stage, row in replay.items():
        name = "identities" if stage == "proof_checks" else stage
        require(row["identical"] and row["max_abs_error"] == 0 and
                sha(ROOT / "runs" / f"{name}.json") == row["sha256"], stage)
    print(f"{len(stages)} recorded outputs match the archived same-machine replay.")
    builds = record("preprints")["papers"]
    audit = record("pdf-audit")
    require(set(builds) == set(audit) == set(MODELS), "papers")
    for name in MODELS:
        paper = builds[name]
        folder = ROOT / "paper"
        src = folder / f"{name}.tex"
        pdf = folder / f"{name}.pdf"
        z = ROOT / "arxiv" / f"{name}-arxiv.zip"
        require(sha(z) == paper["archive_sha256"] and sha(pdf) == paper["pdf_sha256"]
                and paper["clean_rebuilds_identical"], name)
        require(audit[name]["pages"] == paper["pages"] == len(audit[name]["ink_fractions"]),
                "render audit")
        require(pdf.read_bytes().startswith(b"%PDF-") and src.name in paper["source_sha256"],
                name)
        with zipfile.ZipFile(z) as archive:
            require(archive.namelist() == list(paper["source_sha256"]), name)
            for f, digest in paper["source_sha256"].items():
                require(Path(f).name == f and sha(folder/f) == digest and
                        archive.read(f) == (folder/f).read_bytes(), f)
        tex = src.read_text(encoding="utf8")
        labels = re.findall(r"\\label\{([^{}]+)\}", tex)
        require(len(set(labels)) == len(labels), "duplicate label")
        refs = re.findall(r"\\(?:eqref|ref)\{([^{}]+)\}", tex)
        require(set(refs) <= set(labels), "unresolved reference")
        cites = {s.strip() for group in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^{}]+)\}",tex)
                 for s in group.split(",")}
        bib = set(re.findall(r"\\bibitem\{([^{}]+)\}", tex))
        require(cites <= bib, f"missing citations in {name} {cites-bib}")
    print(f"{len(MODELS)} PDFs, {sum(r['pages'] for r in builds.values())} pages, "
          "all source archives and local references checked.")
    spec = importlib.util.spec_from_file_location("assemble", ROOT / "demo" / "build.py")
    assembler = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(assembler)
    html = (ROOT / "demo" / "index.html").read_text(encoding="utf8")
    require(html == assembler.assemble() and "__DATA__" not in html, "stale demo")
    require(len(re.findall(r"<section ", html)) == 10, "figure count")
    for figure in ("comparison","slabs","address","contact"):
        ET.parse(ROOT / "demo" / (figure+".svg"))
    counters = record("demo")
    require(counters["panels"] == 224 and counters["slicePixels"] == 700416 and
            counters["addressTests"] == 1134 and counters["contactTests"] == 240 and
            counters["contactPairs"] == 27, "interactive test counts")
    for doc in [*(ROOT/name for name in ("README.md", "REPRODUCE.md", "SOURCES.md", "VERIFICATION.md",
                                       "READING.md", "FRONTIER.md")), ROOT/"formal"/"README.md",
                ROOT/"notes"/"contacts-protocol.md", ROOT/"notes"/"layers-protocol.md", ROOT/"notes"/"protocol.md", ROOT/"notes"/"reversal-protocol.md", ROOT/"demo"/"index.html"]:
        text = doc.read_text(encoding="utf8")
        links = (re.findall(r'href="([^"]+)"', text) if doc.suffix == ".html"
                 else re.findall(r"\]\(([^)\s]+)\)", text))
        for target in links:
            if target.startswith(("http:", "https:", "#")):
                continue
            path = (doc.parent / target.split("#")[0]).resolve()
            require(path.is_relative_to(ROOT) and path.exists(), f"{doc.name} -> {target}")
    print("Offline supplement, vector previews and local links checked.")


def check_package():
    listing = ROOT / "SHA256SUMS"
    names = set()
    for line in listing.read_text(encoding="utf8").splitlines():
        digest, f = line.split("  ", 1)
        path = ROOT / f
        require(f not in names and path.resolve().is_relative_to(ROOT) and
                path.is_file() and not path.is_symlink() and sha(path) == digest, f)
        names.add(f)
    require({"tests/verify.py", "README.md", "paper/screening.pdf", "run"} <= names,
            "incomplete inventory")
    print(f"{len(names)} SHA-256 digests checked.")
    bundle = ROOT / "quantum-magnet.zip"
    if bundle.exists():
        with zipfile.ZipFile(bundle) as z:
            full = sorted(names | {listing.name})
            require(z.namelist() == ["quantum-magnet/"+f for f in full], "ZIP inventory")
            for f in full:
                require(z.read("quantum-magnet/"+f) == (ROOT/f).read_bytes(), f)
        print("One-click download has exactly the listed files plus the inventory.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--science-only", action="store_true")
    args = parser.parse_args()
    check_physics()
    check_dephasing()
    if not args.science_only:
        check_records()
        check_package()

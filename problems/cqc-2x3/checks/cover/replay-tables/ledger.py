"""Replay the public qubit–qutrit certificate and retain one row per rectangle.

The output directory must be new. The script leaves an extracted copy of
the source, the compiled verifier, per-group tables and a final summary.
It runs the same mathematical tests as the archive. It sends whole tile
files to the interval program, with an additional check on every count.
"""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import argparse
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))
import verify

TOTALS = {"B": [992, 4287, 1855906], "U": [481, 819, 123058], "T": [280, 494, 61596]}
HEADER = "record\tx_min\tx_max\tz_min\tz_max\tleaves\tnodes\tdepth\tdisk_intervals\n"
SCRIPTS = ("auxiliary.py", "identities.py", "examples.py", "vertical.py", "small_scalar.py",
           "small.py", "cap.py", "endpoints.py", "margin.py")


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def prepare(out):
    out.mkdir(parents=True, exist_ok=False)
    src = out/"source"
    verify.extract(src)
    anc = src/"anc"
    for target in ("CoverData", "CoverMarginData"):
        script = {"CoverData": "coverdata.py", "CoverMarginData": "margindata.py"}[target]
        data = subprocess.check_output([sys.executable, "-IB", script], cwd=anc)
        expected = verify.PAPER.parent/"lean"/"CQC"/(target+".lean")
        require(data == expected.read_bytes(), target)
        print("Reconstructed", target, flush=True)
    for name in SCRIPTS:
        subprocess.run([sys.executable, "-IBu", name], cwd=anc, check=True)
    return anc


def check_group(out, replay, heads, exe, path):
    group = replay.grams.read_file(path)
    label = path.stem
    kind = group["kind"]
    require(kind == label[0] and kind in TOTALS, label)
    payload, tags, boxes = replay.encode(heads, group, label)
    require(len(boxes) == len(tags) == len(group["rectangles"]) > 0, label)
    raw = subprocess.check_output([str(exe)], input=payload, text=True)
    lines = [HEADER]
    for index, (line, tag, box) in enumerate(zip(raw.splitlines(), tags, boxes, strict=True), 1):
        name, *values = line.split()
        require(name == tag == f"{label}-{index}", "unexpected address")
        leaves, nodes, depth, visits = map(int, values)
        require(nodes == 2*leaves-1 and leaves > 0 and visits > 0, "invalid tree counts")
        require(0 <= depth < leaves and leaves <= 2**depth, "invalid subdivision depth")
        require(tuple(group["rectangles"][index-1][0]) == box, "changed rectangle")
        row = [name, *box, leaves, nodes, depth, visits]
        lines.append("\t".join(map(str, row))+"\n")
    target = out/(label+".tsv")
    with target.open("x") as f:
        f.writelines(lines)
    require(target.read_text() == "".join(lines), label)
    print(label, len(boxes), "rows checked", flush=True)
    return boxes, set(group["atoms"]), target


def recount(tables, expected):
    totals = {k: [0, 0, 0] for k in TOTALS}
    seen = set()
    for file in tables:
        lines = file.read_text().splitlines(keepends=True)
        require(lines and lines[0] == HEADER, "missing header")
        for j, line in enumerate(lines[1:], 1):
            name, *fields = line.split()
            require(name == f"{file.stem}-{j}", name)
            x, u, z, v, leaves, nodes, depth, visits = map(int, fields)
            require((x, u, z, v) not in seen, "duplicate rectangle")
            seen.add((x, u, z, v))
            current = totals[name[0]]
            current[0] += 1
            current[1] += leaves
            current[2] += visits
    require(totals == TOTALS and len(seen) == 1753 and seen == expected, "table totals")
    return totals


def run(out, jobs):
    anc = prepare(out)
    sys.path.insert(0, str(anc))
    import replay
    from controls import controls
    require(replay.HERE == anc and replay.__file__ == str(anc/"replay.py"), "archive import")
    heads = replay.grams.catalogue()
    require(len(heads) == 77 and sum(k.startswith("B") for k in heads) == 44, "fixed comparisons")
    exe = out/"intervals"
    replay.build(exe)
    controls(exe, heads)
    files = sorted((anc/"tiles").glob("*.gz"))
    require(len(files) == 26 and len({p.stem for p in files}) == 26, "tile files")
    boxes, used, tables = [], set(), []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        work = [pool.submit(check_group, out, replay, heads, exe, f) for f in files]
        for task in work:
            group, atoms, target = task.result()
            boxes.extend(group)
            used.update(atoms)
            tables.append(target)
    require(used == set(heads), "unused or missing fixed comparison")
    require(len(boxes) == len(set(boxes)) == 1753, "addresses")
    totals = recount(tables, set(boxes))
    slabs = replay.domain.sweep(boxes)
    secants = sum(item[3] == "secant" for item in slabs)
    require(len(slabs) == 250 and secants == 129, "domain coverage")
    # Check the generated table against the full decoded input once more.
    expected = {tuple(b) for f in files for b, _ in replay.grams.read_file(f)["rectangles"]}
    require(expected == set(boxes), "different tested domain")
    result = dict(archive=sha(verify.ARCHIVE), comparisons=len(heads), totals=totals,
                  rectangles=len(boxes), slabs=len(slabs), secants=secants,
                  tables={f.name: sha(f) for f in tables})
    dest = out/"summary.json"
    with dest.open("x") as f:
        json.dump(result, f, sort_keys=True, indent=2)
        f.write("\n")
    require(json.loads(dest.read_text()) == result, "summary readback")
    print("Checked", totals)
    print("Verified 1,753 distinct rectangles, 250 slabs and 129 secant tests.")
    print("Summary SHA-256", sha(dest))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="new output directory")
    parser.add_argument("--jobs", type=int, default=1, choices=range(1, 9))
    args = parser.parse_args()
    run(args.directory.resolve(), args.jobs)

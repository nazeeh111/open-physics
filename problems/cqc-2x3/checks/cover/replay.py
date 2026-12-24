"""Replay the interval certificates and verify coverage with exact endpoints."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
import os
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import domain
import grams

require = grams.require


def integers(data, n):
    require(len(data) == n and all(type(v) is int and abs(v) < 2**63 for v in data),
            f"expected {n} signed integers")


def encode(heads, group, label):
    """There is one source of bounds and coefficients, the checked Gram file."""
    require(set(group) == {"kind","atoms","rectangles"}, "tile fields")
    kind, atoms, rows = group["kind"], group["atoms"], group["rectangles"]
    require(kind in ("B","U","T") and label[0] == kind, "tile type")
    require(0 < len(atoms) < 1000 and len(atoms) == len(set(atoms)), "tile bank")
    require(0 < len(rows) <= 1_000_000, "tile count")
    text = [kind, str(len(atoms))]
    for uid in atoms:
        require(uid[0] == kind and uid in heads, "unverified atom")
        head = heads[uid]
        require(head[0] == uid, "mismatched atom")
        integers(head[1:], 33 if kind == "B" else 25)
        text.append(" ".join(map(str, head)))
    text.append(str(len(rows)))
    n = (2 if kind == "B" else 3)*len(atoms) + {"B":54, "U":47, "T":24}[kind]
    tags = []
    boxes = []
    for j, (box, vertices) in enumerate(rows):
        integers(box, 4)
        boxes.append(tuple(box))
        tag = f"{label}-{j+1}"
        tags.append(tag)
        text.append(tag + " " + " ".join(map(str, box)))
        require(len(vertices) == 4, "missing vertex")
        for v in vertices:
            integers(v, n)
            text.append(" ".join(map(str, v)))
    return "\n".join(text) + "\n", tags, boxes


def verify_group(exe, heads, group, label):
    payload, tags, boxes = encode(heads, group, label)
    run = subprocess.run([str(exe)], input=payload, text=True, stdout=subprocess.PIPE, check=True)
    lines = run.stdout.splitlines()
    require(len(lines) == len(tags), "partial interval run")
    count = depth = visits = 0
    for tag, line in zip(tags, lines):
        key, leaves, nodes, d, seen = line.split()
        require(key == tag, "unexpected rectangle label")
        require(int(leaves)>0 and int(nodes)==2*int(leaves)-1 and int(seen)>0, "interval counts")
        depth = max(depth, int(d))
        count += int(leaves)
        visits += int(seen)
    print(label, len(boxes), "rectangles,", count, "leaves, depth", depth,
          "with", visits, "disk intervals visited", flush=True)
    return boxes, count, visits


def build(exe):
    cmd = [os.environ.get("CXX", "c++"), "-std=c++20", "-O3", "-fno-fast-math", "-ftrapv",
           str(HERE / "cover.cpp"), "-o", str(exe)]
    subprocess.run(cmd, check=True)


def check_intervals(program, heads, jobs):
    # A worker checks one complete rectangular sublist. A single failure is fatal.
    pieces = []
    used = set()
    expected = []
    totals = {k:[0,0,0] for k in "BUT"}
    size = 16
    for path in sorted((HERE/"tiles").glob("*.gz")):
        data = grams.read_file(path)
        require(set(data) == {"kind","atoms","rectangles"}, "unknown group data")
        kind = data["kind"]
        used.update(data["atoms"])
        rows = data["rectangles"]
        require(rows, "empty group")
        expected += [tuple(b) for b, v in rows]
        for offset in range(0,len(rows),size):
            name = f"{path.stem}.{offset+1}"
            subset = dict(data,rectangles=rows[offset:offset+size])
            pieces.append((name,subset))
    require(used==set(heads), "unused or missing identity")
    require(len(expected)==len(set(expected)), "duplicate rectangle")
    require(len(expected)==1753, "unexpected family size")
    # Series evaluations near the circle usually take longer.
    pieces.sort(key=lambda pair: -max(b[1]**2+b[3]**2 for b,v in pair[1]["rectangles"]))
    boxes = []
    with ThreadPoolExecutor(max_workers=jobs) as executor:
        todo = {executor.submit(verify_group,program,heads,data,label): data["kind"]
                for label,data in pieces}
        for finished in as_completed(todo):
            covered, leaves, seen = finished.result()
            boxes.extend(covered)
            v = totals[todo[finished]]
            v[0] += len(covered)
            v[1] += leaves
            v[2] += seen
    require(sorted(boxes)==sorted(expected), "partial replay")
    print("Rectangles, leaves, disk intervals by type", totals, flush=True)
    parts = domain.sweep(boxes)
    require(len(parts)==250 and sum(p[3]=="secant" for p in parts)==129, "domain counts")
    print(len(boxes), "closed rectangles,", len(parts), "slabs,",
          sum(p[3]=="secant" for p in parts), "uses of the secant test",flush=True)
    print("The interval comparisons and the domain check passed.", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs",type=int,default=1,choices=range(1,9),
                   help="simultaneous C++ workers, default 1")
    args = p.parse_args()
    for script in ("auxiliary.py","identities.py","examples.py","vertical.py","small_scalar.py","small.py",
                   "cap.py","endpoints.py","margin.py"):
        subprocess.run([sys.executable,"-I","-B","-u",str(HERE/script)],check=True)
    heads = grams.catalogue()
    require(sum(k.startswith("B") for k in heads)==44 and len(heads)==77,
            "unexpected number of comparisons")
    with tempfile.TemporaryDirectory() as tmp:
        program = Path(tmp) / "intervals"
        build(program)
        from controls import controls
        controls(program,heads)
        check_intervals(program,heads,args.jobs)
    print("All mathematical checks completed successfully.",flush=True)


if __name__ == "__main__":
    main()

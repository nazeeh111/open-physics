"""Collect proposed pivot lists without changing any acceptance test.

The source of the proposals is a reporting copy of the paper's C++ program.
They are untrusted inputs to Lean. Only a completed proof of Enclose.check
gives a Lean certificate for a rectangle.
"""
import argparse
from importlib.util import module_from_spec, spec_from_file_location
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
COVER = HERE.parent.parent / "checks" / "cover"
sys.path.insert(0, str(COVER))
import grams


# The Gram proof scripts also import a file named replay.py.
# Bind this reader to the cover encoder, independent of import order.
spec = spec_from_file_location("cqc_cover_replay", COVER/"replay.py")
if spec is None or spec.loader is None:
    raise ImportError("cannot load cover encoder")
replay = module_from_spec(spec)
spec.loader.exec_module(replay)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def insert(text, at, addition):
    require(text.count(at) == 1, "could not locate " + at)
    return text.replace(at, addition + at)


def validate_inputs(folder):
    manifest = (folder / "inputs.sha256").read_text().splitlines()
    entries = {}
    for row in manifest:
        key, name = row.split()
        if name.startswith("anc/"):
            rel = name[4:]
            require(rel not in entries, rel)
            entries[rel] = key
            require(sha256((folder / rel).read_bytes()).hexdigest() == key, rel)
    for sub in ("grams", "tiles"):
        files = {str(p.relative_to(folder)) for p in (folder/sub).glob("*.gz")}
        require(files == {s for s in entries if s.startswith(sub + "/")}, sub)
    require(len(entries) == 125, "ancillary file count")


def compiler(folder, out):
    out.mkdir(parents=True, exist_ok=False)
    for name in ("disk.hpp", "interval.hpp"):
        shutil.copyfile(folder / name, out / name)
    hpp = (folder / "matrices.hpp").read_text()
    hpp = insert(hpp, "int failure;", "string guide;\n")
    hpp = insert(hpp, "        R m[9][9];", "        int perm[9]={0,1,2,3,4,5,6,7,8};\n")
    hpp = insert(hpp, "            if(p!=r){", """            if(id==15||id==16){
                swap(perm[r],perm[p]);
                guide += char('0'+perm[r]);
                if(r==n-1)guide += " ";
            }
""")
    (out / "matrices.hpp").write_text(hpp)
    cpp = (folder / "cover.cpp").read_text()
    cpp = insert(cpp, "        bool ok=false;", "        guide.clear();\n")
    cpp = insert(cpp, "        if(ok){leaves++;", '        if(ok)cerr<<"leaf "<<guide<<endl;\n')
    cpp = insert(cpp, "        if(byx)return", '        cerr<<(byx?"first":"second")<<endl;\n')
    (out / "cover.cpp").write_text(cpp)
    exe = out / "orders"
    subprocess.run([os.environ.get("CXX", "c++"), "-std=c++20", "-O3",
                    "-fno-fast-math", "-ftrapv", str(out / "cover.cpp"), "-o", str(exe)],
                   check=True)
    return exe


def read_order(lines, code, depth=0):
    require(depth <= 9, "unexpected subdivision depth")
    items = next(lines).split()
    if items in (["first"], ["second"]):
        a, na, da = read_order(lines, code, depth+1)
        b, nb, db = read_order(lines, code, depth+1)
        return [items[0], a, b], na+nb, max(da, db)
    require(len(items) == 19 and items[0] == "leaf", items[:3])
    split = [items[1:10], items[10:]]
    dimensions = {"B": (5, 9), "U": (5, 8), "T": (4, 6)}
    for words, size in zip(split, dimensions[code[0]], strict=True):
        for word in words:
            require(sorted(map(int, word)) == list(range(size)), (code, word))
    return split, 1, depth


def run_group(exe, heads, group, code, offset):
    payload, tags, boxes = replay.encode(heads, group, f"{code}.{offset+1}")
    result = subprocess.run([str(exe)], input=payload, capture_output=True, text=True, check=True)
    trace = iter(result.stderr.splitlines())
    output = {}
    for i, (box, tag, line) in enumerate(zip(boxes, tags, result.stdout.splitlines(), strict=True)):
        name, leaves, nodes, depth, seen = line.split()
        tree, count, levels = read_order(trace, code)
        require(name == tag and int(leaves) == count and int(nodes) == 2*count-1, tag)
        require(int(depth) == levels and int(seen) > 0, tag)
        key = f"r{code}_{offset+i+1:04d}"
        output[key] = dict(box=box, tree=tree, leaves=count, depth=levels, seen=int(seen))
    require(next(trace, None) is None, "unused trace")
    return {"payload": sha256(payload.encode()).hexdigest(), "entries": output}


def data_headers(folder):
    out = {}
    for file in sorted((folder / "grams").glob("*.gz")):
        atom = grams.read_file(file)
        require(file.stem == atom["id"] and file.stem not in out, file.name)
        out[file.stem] = [file.stem, *atom["bounds"], atom["common"], *atom["coefficients"]]
    require(len(out) == 77, "comparison count")
    return out


def collect(folder, dest, group=None, limit=None):
    validate_inputs(folder)
    exe = compiler(folder, dest / "reporting")
    heads = data_headers(folder)
    total = leaves = visits = 0
    for path in sorted((folder / "tiles").glob("*.gz")):
        code = path.stem
        if group is not None and code != group:
            continue
        data = grams.read_file(path)
        rows = data["rectangles"][:limit]
        for start in range(0, len(rows), 16):
            block = dict(data, rectangles=rows[start:start+16])
            obj = run_group(exe, heads, block, code, start)
            filename = dest / f"{code}.{start+1}.json"
            with filename.open("x") as f:
                json.dump(obj, f, separators=(",", ":"), sort_keys=True)
                f.write("\n")
            for val in obj["entries"].values():
                total += 1
                leaves += val["leaves"]
                visits += val["seen"]
            print(filename.name, total, leaves, visits, flush=True)
    require(total > 0, "no matching rectangles")
    if group is None and limit is None:
        require(total == 1753, "rectangle count")
    print(f"Collected {total} matrix proposals on {leaves} leaves with {visits} disk intervals.",
          flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--group", help="one of the 26 groups, for example B01")
    parser.add_argument("--limit", type=int, help="maximum number of entries per group")
    args = parser.parse_args()
    if args.limit is not None:
        require(args.limit > 0, "positive limit required")
    dest = args.directory.resolve()
    dest.mkdir(parents=True, exist_ok=False)
    collect(COVER, dest, args.group, args.limit)


if __name__ == "__main__":
    main()

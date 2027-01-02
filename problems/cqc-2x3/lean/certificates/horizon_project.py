"""Check the 1,049-row assembly transcript and the fourteen optimal bounds.

Source checks and replay transcripts do not replace a Lean kernel build.
For the build use expanded_project.py --current --prepare on a fresh path,
then run this script with --extend on the result. Python 3.11+ suffices.
"""
from pathlib import Path
from collections import Counter
from hashlib import sha256
import argparse
import csv
import json
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from budget_project import reports, identifiers, require
from lower_project import source, digest, read_pairs, sweep

BASE = HERE/"current"
PIN = "6503012b099eb1b870db7e5ed21df395d4f3e974"
GRAPH = "258d5753235ea73d330fc12657a82210d6e26ccc590099c6dfc005105a8c74bf"
EXTRA = ["RadialInventory","PrivateCorners","AnchorCriterion","AnchorPath",
         "LowerFamilies","SharedMinimum"]
NEW = ["AnchorTerminal","AnchorHorizon","HorizonPrice"]


def geometry():
    with (HERE/"reach/reach.csv").open() as f:
        rows = list(csv.DictReader(f))
    require([int(r["index"]) for r in rows] == list(range(1753)), "catalogue")
    table = [tuple(int(r[k]) for k in ("left","right","bottom","top")) for r in rows]
    current = json.loads((BASE/"radial.json").read_bytes())
    ids = current["ids"]
    original = json.loads((HERE/"extended/radial.json").read_bytes())["ids"]
    require(ids == sorted(set(ids)) and len(ids) == 1049 and set(original) < set(ids), "indices")
    joined = (BASE/"CQC/CurrentRows.lean").read_text()
    bounds = source("AnchorHorizon").read_text()
    require(identifiers(joined) == ids == identifiers(bounds), "address lists")
    for block in ["Matrix","Disk"]:
        hits = re.findall(r"^import CQC\.Proof"+block+r"(\d+)$", joined, re.M)
        require(list(map(int, hits)) == ids, block)
    steps = re.findall(r"^  apply step (\d+) Checked\.matrix(\d+) Checked\.disk(\d+)$",
                       joined, re.M)
    require([tuple(map(int, s)) for s in steps] == [(i,i,i) for i in ids], "pairing")
    blocks = re.findall(r"^private theorem block(\d+) : Good \[([0-9,]+)\]", joined, re.M)
    require([int(i) for i,_ in blocks] == list(range(33)), "block numbers")
    require([int(k) for _,r in blocks for k in r.split(",")] == ids, "concatenation")
    corners = [(l,max(l,b)) for l,_,b,_ in table]
    radii = [x*x+z*z for x,z in corners]
    first = min((d,i) for i,d in enumerate(radii) if i not in ids)
    require(first == (3442000000000000,475) and corners[475] == (29000000,51000000),
            "first obstruction")
    require(current["corner"] == 475 and current["cutoff"] == first[0], "metadata")
    require(sum(d < first[0] for d in radii) == current["inside"] == 697, "strict cost")
    require((10**16 + first[0])*10000 == 6721*2*10**16, "purity endpoint")
    require(not set(ids).intersection({927,1263}), "reduced criterion")
    obstructions, caps = sweep(table, ids)
    match = re.search(r"def rest : List Address :=\s*\[([0-9,]+)\]", bounds)
    require(match and "limits = Path.Terminal.steps 994 rest" in bounds, "terminal step")
    omitted = [994] + list(map(int, match[1].split(",")))
    require(not set(omitted).intersection(ids), "witness list")
    require(obstructions == [corners[i] for i in omitted], "horizontal sweep")
    require(caps == read_pairs(bounds, "limits") and len(caps) == 14, "limits")
    require(obstructions[-1] == (41666666,42000000) and
            caps[-1] == (42000000,42000000), "diagonal")
    costs = [{i for i,(a,t) in enumerate(corners) if a < x and t < z} for x,z in caps]
    required = set.union(*costs)
    require(required <= set(ids) and len(required) == 959, "shared cost")
    require([len(c) for c in costs] == [68,202,209,289,192,213,285,357,425,538,587,585,576,555],
            "individual costs")
    require(sum(map(len,costs)) == 5081, "sum")
    area = sum((x-a)*(2*z-x-a) for (a,_),(x,z) in zip([(0,0)]+caps,caps))
    require(area == 3647309421000000, "twice the scaled lower-set area")
    print("Reconstructed all 14 maximal pairs. Joint cost 959. Purity cutoff 6721/10000.")


def dependencies():
    names = []
    for n in NEW:
        text = source(n).read_text()
        require(not re.search(r"\b(?:sorry|admit|sorryAx|native_decide|unsafe|axiom|"
                              r"ofReduceBool|ofReduceNat|implemented_by|extern)\b",text), n)
        hits = re.findall(r"^#print axioms (\S+)$", text, re.M)
        require(hits,n)
        names.extend(hits)
    reports(names, (BASE/"horizon-axioms.txt").read_text().splitlines())
    replay = (BASE/"horizon-replay.txt").read_text()
    require(re.findall(r"^Replayed CQC\.(\w+) ", replay, re.M) == NEW, "three modules")
    require("Passed 3 modules with 25 replayed, 0 repeated and 0 excluded declarations."
            in replay, "geometry replay")
    print("Matched",len(names),"named geometry reports and the 25-declaration replay.")


def receipt():
    from expanded_project import use_current, selected, helpers
    use_current()
    packet,data,_,files,caches = selected()
    log = (BASE/"assembly.txt").read_text()
    require(PIN in log and "Accepted 1049 distinct rows together." in log, "run")
    actual = re.findall(r"^Matched ([\w-]+) (\d+) objects$", log, re.M)
    counts = Counter(caches[data["proofs"][n]["job"]]["key"] for n in files)
    require(len(counts) == len(actual) == 186 and sum(counts.values()) == 36249, "scope")
    require({k:int(n) for k,n in actual} == counts, "objects per job")
    jobs = re.findall(r"^JOIN (\w+) ([0-9a-f]{64}) ([0-9a-f]{64})$", log, re.M)
    order = helpers(data,files)+["CurrentRows","CurrentRelease"]
    require(len(jobs) == 34 and [n for n,_,_ in jobs] == order, "assembly order")
    names = []
    for n,h,_ in jobs:
        f = BASE/"CQC"/(n+".lean") if n in packet["sources"] else source(n)
        require(digest(f) == h,n)
        names.extend(re.findall(r"^#print axioms (\S+)$",f.read_text(),re.M))
    require(len(names) == 184 and "CQC.Cover.Support.current_product" in names, "reports")
    reports(names,[s for s in log.splitlines() if s.startswith("'")])
    replayed = re.findall(r"^Replayed CQC\.(\w+) \((\d+)\)$", log, re.M)
    require([n for n,_ in replayed] == order, "module order")
    totals = re.findall(r"^Passed (\d+) modules with (\d+) replayed, 0 repeated and "
                        r"0 excluded declarations\.$", log, re.M)
    require([int(n) for n,_ in totals] == [1]*29+[5], "replay groups")
    by_file = [int(v) for _,v in replayed]
    require(sum(by_file) == 810 and [int(v) for _,v in totals] ==
            by_file[:29]+[sum(by_file[29:])], "replay totals")
    print("Matched 186 cache groups, 34 sources, 184 reports and 810 replayed declarations.")


def extend(dest):
    require(dest.is_dir() and not dest.is_symlink(), "newly prepared project required")
    dest = dest.resolve(strict=True)
    d = dest/"CQC"
    manifest = dest/"expanded-source.sha256"
    target = dest/"horizon-source.sha256"
    require(d.is_dir() and not d.is_symlink() and not manifest.is_symlink()
            and digest(manifest) == GRAPH, "expected the current source manifest")
    require(not target.exists() and not target.is_symlink(), "already extended")
    led = dict((k,h) for h,k in (s.split() for s in manifest.read_text().splitlines()))
    require(len(led) == 39096, "current graph")
    for k,h in led.items():
        f = dest/k
        require(f.is_file() and not f.is_symlink() and digest(f) == h, k)
    for n in EXTRA + NEW:
        k = "CQC/"+n+".lean"
        f = dest/k
        require(k not in led and not f.exists() and not f.is_symlink(),k)
        for m in re.findall(r"^import CQC\.(\w+)$", source(n).read_text(), re.M):
            require("CQC/"+m+".lean" in led,(n,m))
        led[k] = digest(source(n))
    for n in EXTRA + NEW:
        k = "CQC/"+n+".lean"
        f = dest/k
        with f.open("xb") as stream:
            stream.write(source(n).read_bytes())
        require(digest(f) == led[k], k)
    raw = "".join(h+"  "+k+"\n" for k,h in sorted(led.items())).encode("ascii")
    with target.open("xb") as stream:
        stream.write(raw)
    print(len(led),"sources including the geometric proofs.",sha256(raw).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    option = parser.add_mutually_exclusive_group(required=True)
    option.add_argument("--check",action="store_true")
    option.add_argument("--extend",type=Path)
    args = parser.parse_args()
    geometry()
    dependencies()
    receipt()
    if args.extend is not None:
        extend(args.extend)

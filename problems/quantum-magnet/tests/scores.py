"""Read raw thermal paths without importing the solver. Python >= 3.10."""
from collections import Counter
from pathlib import Path
import argparse
import json
import math

ROOT = Path(__file__).resolve().parents[1]
HEADER = ("device", "qubits", "checks", "degree", "s", "degree_s", "time",
          "readout", "paths", "I", "X", "Z", "Y", "bit_flips", "phase_flips",
          "Bell_overlap", "Wilson_lo", "Wilson_hi", "jumps", "violations")


def require(ok, why):
    if not ok:
        raise ValueError(why)


def read(name):
    return json.loads((ROOT/"runs"/(name+".json")).read_text())


def interval(k, m):
    # Invert |k - mp| <= z sqrt(mp(1-p)).
    z = 1.959963984540054
    mid = (2*k+z*z)/(2*(m+z*z))
    h = z*math.sqrt(z*z+4*k*(1-k/m))/(2*(m+z*z))
    return max(0., mid-h), min(1., mid+h)


def check_bare(data):
    bare = read("bare")
    n = bare["trials"]
    require(n == data["bare_n"] == 20000 and bare["seed"] == 898982722, "bare control")
    require(bare["times"] == data["times"], "bare endpoints")
    for t, point, hist in zip(data["times"],bare["points"],data["bare"],strict=True):
        tally = Counter(map(int,point["outcomes"]))
        require(hist == [tally[k] for k in range(4)] and sum(hist) == n, "bare frequencies")
        require(abs(point["events"]-3*n*t) <= 6*math.sqrt(3*n*t)+1
                and point["cost"] == 0, "bare clock")
        for j, count in enumerate(hist):
            p = (1 + (3 if j == 0 else -1)*math.exp(-4*t))/4
            require(abs(count-n*p) <= 6*math.sqrt(n*p*(1-p))+1, "bare score")


def statistics(data):
    require(data["trials"] == 512 and data["times"] == [0, .125, .5, 2, 8], "protocol")
    check_bare(data)
    columns = read("contacts")["runs"]
    devices = [(17244, 6, columns[2]), (18684, 6, columns[3]),
               (16932, 6, columns[4]), (2*93**2, 4, None)]
    labels = ["folded", "reversed", "all_plus", "toric"]
    require([d["model"] for d in data["devices"]] == labels, "device order")
    paths = data["trials"]
    for i, (d, (n, degree, ref)) in enumerate(zip(data["devices"], devices, strict=True)):
        checks = sum(ref["after"]["rows"]) if ref else n
        require((n,degree,checks) == (d["qubits"],d["degree"],d["checks"]), "device")
        settings = [2,3,4] if ref else [2,3,4,4.5,6]
        for j, (s, arm) in enumerate(zip(settings,d["series"],strict=True)):
            require(s == arm["beta_delta_log2"] and
                    arm["seed"] == 1000007009+3100013*i+30203*j, "arm seed or temperature")
            last = 0
            for t, point in zip(data["times"],arm["points"],strict=True):
                jumps, cost = point["events"], point["cost"]
                require(last <= jumps and 0 <= cost <= min(checks*paths,degree*jumps),
                        "event clock or violation count")
                last = jumps
                raw = point["outcomes"]
                require(len(raw) == paths and set(raw) <= set("0123456789abcdef"), "path encoding")
                if t == 0:
                    require(jumps == cost == 0 and raw == "0"*paths, "initialization")
                for offset, name in enumerate(("direct","descent")):
                    counts = Counter(divmod(int(c,16),4)[offset] for c in raw)
                    a,x,z,y = (counts[l] for l in range(4))
                    require(a+x+z+y == paths, "joint Pauli partition")
                    lo, hi = interval(a,paths)
                    yield (labels[i],n,checks,degree,s,s*degree,t,name,paths,
                           a,x,z,y,x+y,z+y,*[format(v,".6f") for v in (a/paths,lo,hi)],
                           jumps,cost)


def check_paper(records):
    # Compare each printed cell with the raw paths, not a rounded figure.
    tex = (ROOT/"paper"/"incidence.tex").read_text(encoding="utf8")
    data = tex.split("% BEGIN PATH COUNTS\n",1)[1].split("% END PATH COUNTS",1)[0]
    table = [line.strip() for line in data.splitlines() if "&" in line]
    labels = {"folded":"Folded", "reversed":"Reversed", "all_plus":"All plus", "toric":"Toric"}
    expected = []
    for i in range(0,len(records),10):
        d = records[i:i+10]
        k = d[5]
        require(k[6] == .5 and k[7] == "descent","time ordering")
        cells = [labels[k[0]], str(k[4])]
        cells.extend(str(d[t][9])+"/"+str(d[t+1][9]) for t in (2,4,6,8))
        cells.extend(map(str,k[13:15]))
        expected.append(" & ".join(cells)+" "+chr(92)*2)
    require(table == expected, "printed thermal table")


def report(write=False):
    records = list(statistics(read("decoding")))
    require(len(records) == 140, "incomplete settings")
    rows = ["\t".join(map(str, row)) for row in [HEADER]+records]
    text = "\n".join(rows)+"\n"
    target = ROOT/"runs"/"thermal.tsv"
    if write:
        target.write_text(text, encoding="utf8")
    require(target.read_text(encoding="utf8") == text, "rebuild the score table")
    if not write:
        check_paper(records)
        log = (ROOT/"runs"/"decoding-replay.txt").read_text().splitlines()
        expected = []
        for i in range(0,len(records),10):
            arm = records[i:i+10]
            counts = [[arm[j][9],arm[j+1][9]] for j in range(0,10,2)]
            expected.append(" ".join(map(str,[arm[0][0],arm[0][1],arm[0][4],counts,arm[-1][-2]])))
        require(log == expected + ["All event totals and endpoint decisions match."],
                "recorded whole-run replay")
    totals = sum(row[-2] for row in records if row[6] == 8 and row[7] == "direct")
    print("14 thermal settings, 7168 paths,",totals,"jumps. Both reads checked.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true",help="Replace the summary table.")
    report(parser.parse_args().write)

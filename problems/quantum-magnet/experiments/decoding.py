"""Continuous thermal tests of a stored Bell half on compact check lists.

Base data start in the common plus sector. The two reads use the same path.
All random numbers are generated inside decoding.cpp. Only --record writes
runs/decoding.json. A C++17 compiler is required.
"""
from __future__ import annotations
from collections import Counter
from pathlib import Path
import argparse, hashlib, json, math, os, shutil, subprocess, tempfile
import contacts as c

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
TIMES = [0., .125, .5, 2., 8.]
SAMPLES = 512
MODELS = [
    ("folded",2,1,False,None,6, [2,3,4]),
    ("reversed",2,1,True,None,6, [2,3,4]),
    ("all_plus",2,1,False,True,6,[2,3,4]),
    ("toric",0,93,False,None,4,[2,3,4,4.5,6])
]


def serialize(n,x,z,a,b):
    assert len(a)==len(b) and len(a)%2==1
    pieces = [f"{n} {len(x)+len(z)} {len(a)}"]
    for axis,rows in ((1,x),(2,z),(1,a),(2,b)):
        pieces.extend(" ".join(map(str, [axis, len(row), *sorted(row)])) for row in rows)
    return "\n".join(pieces)+"\n"


def simulate(exe,model,settings):
    text = model+str(len(settings))+"\n"
    for trial,beta,seed in settings:
        text += " ".join(map(str,[beta,trial,seed,len(TIMES),*TIMES]))+"\n"
    out = subprocess.run([str(exe)],input=text,text=True,capture_output=True,check=True)
    rows = [[int(j) for j in row.split()] for row in out.stdout.splitlines()]
    assert len(rows)==sum(s[0] for s in settings)
    for row in rows:
        assert len(row)==4*len(TIMES) and row[:4]==[0]*4
        assert row[3::4]==sorted(row[3::4])
        assert all(0<=j<4 for j in row[::4]+row[1::4])
    return rows


def control(exe):
    # One zero Hamiltonian spin with a constant identity check.
    n = 20000
    rows = simulate(exe,serialize(1,[set()],[],[{0}],[{0}]),[(n,0,898982722)])
    counts = []
    for i,t in enumerate(TIMES):
        hist = Counter(row[4*i] for row in rows)
        assert all(r[4*i]==r[4*i+1] and not r[4*i+2] for r in rows)
        for p in range(4):
            q = (1+(3 if p==0 else -1)*math.exp(-4*t))/4
            assert abs(n*q-hist[p])<=6*math.sqrt(n*q*(1-q))+1
        counts.append([hist[j] for j in range(4)])
    return counts


def run(exe):
    bare = control(exe)
    outputs = []
    for model,(label,m,base,rev,mode,d,betas) in enumerate(MODELS):
        grid = c.Device(m,base,reverse=rev,flat=mode)
        grid.prune()
        x,z = grid.logical()
        n = len(grid.where)
        assert max(Counter(q for row in grid.stars+grid.faces for q in row).values())==d
        obj = serialize(n, grid.stars, grid.faces, x, z)
        variants = []
        for k,beta in enumerate(betas):
            seed = 1000007009+3100013*model+30203*k
            rows = simulate(exe,obj,[(SAMPLES,beta,seed)])
            table = []
            for j,t in enumerate(TIMES):
                joint = "".join(format(row[4*j]*4+row[4*j+1],"x") for row in rows)
                assert len(joint)==SAMPLES
                table.append(dict(outcomes=joint, cost=sum(r[4*j+2] for r in rows),
                                  events=sum(r[4*j+3] for r in rows)))
            results = [[sum(r[4*j+a]==0 for r in rows) for a in (0,1)] for j in range(len(TIMES))]
            print(label,n,beta,results,table[-1]["events"],flush=True)
            variants.append(dict(beta_delta_log2=beta,seed=seed,points=table))
        outputs.append(dict(model=label,qubits=n,degree=d,
                            checks=len(grid.stars)+len(grid.faces),
                            input_sha256=hashlib.sha256(obj.encode()).hexdigest(),series=variants))
    return dict(sources={f.name:hashlib.sha256(f.read_bytes()).hexdigest()
                         for f in (HERE/"decoding.cpp",HERE/"decoding.py",HERE/"contacts.py")},
                legend="One hex digit per trajectory at each time. Its value is 4*direct+descent. "
                       "Each outcome is 0 for identity, 1 for X, 2 for Z, 3 for Y. "
                       "cost and events sum over trajectories. beta_delta_log2 means beta*Delta/log(2).",
                trials=SAMPLES, times=TIMES, bare_n=20000, bare=bare, devices=outputs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record",action="store_true")
    args = parser.parse_args()
    target = ROOT/"runs"/"decoding.json"
    compiler = os.environ.get("CXX",shutil.which("clang++") or "c++")
    env = dict(os.environ,CLANG_MODULE_CACHE_PATH=str(ROOT/"work"/"clang-cache"))
    with tempfile.TemporaryDirectory(dir=ROOT/"work",prefix="read-",ignore_cleanup_errors=True) as d:
        exe = Path(d)/"sim"
        subprocess.run([compiler,"-std=c++17","-O3","-Wall","-Wextra","-pedantic",
                        str(HERE/"decoding.cpp"),"-o",str(exe)],env=env,check=True)
        result = run(exe)
    if args.record:
        temp = ROOT/"work"/"decoding.new"
        temp.write_text(json.dumps(result,indent=2,allow_nan=False)+"\n")
        temp.replace(target)
    else:
        assert result == json.loads(target.read_text()), "replay differs"
        print("All event totals and endpoint decisions match.")


if __name__ == "__main__":
    main()

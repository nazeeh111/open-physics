"""Paired staggered order tests. Run ./run experiments/layers.py from the project.
The default checks the stored data. --record replaces the reference data.
"""
from pathlib import Path
import argparse
import hashlib
import json
import math
import os
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TIMES = [0,1,2,4,8,12,16,24,32,48,64,80,96,128,160,192]
FIRST = 727181


def grid():
    for length, width, beta, h in ((8,4,.55,.125), (24,12,.55,.125),
            (24,12,.6,.125), (24,12,.5,.0625), (24,12,.5,.125),
            (24,12,.52,1/12)):
        yield "pilot", length, width, beta, h, 1024, False
    for length, widths, seeds in ((24,(4,6,12),6),(48,(4,8,12,24),4)):
        for offset in range(seeds):
            for width in widths:
                for beta in (.5,.55):
                    yield "paired", length, width, beta, .125, FIRST+offset, offset == 0


def collect(exe):
    rows = []
    shared = {}
    with subprocess.Popen([str(exe)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                          text=True) as worker:
        for group, L, width, beta, h, seed, image in grid():
            params = [L, width, beta, h, seed, len(TIMES), int(image), *TIMES]
            worker.stdin.write(" ".join(map(str,params))+"\n")
            worker.stdin.flush()
            line = worker.stdout.readline()
            if not line:
                raise RuntimeError((params,worker.poll()))
            frames = json.loads(line)
            assert len(frames) == len(TIMES)
            n = L**3
            for time,(proposals,control,field) in zip(TIMES,frames,strict=True):
                assert abs(proposals-n*time) <= 8*math.sqrt(n*time)
                key = L,beta,seed,time
                # The field-alignment statistic uses the requested slab width
                # even for the control. Compare width-independent observations.
                signature=(proposals,control[0],control[2],control[3:])
                assert shared.setdefault(key,signature)==signature
                for row in (control,field):
                    m,q,b = row[:3]
                    assert abs(m)+abs(q)<=n and 0<=b<=3*n and abs(q)<=b*width
                    assert m%2==q%2==b%2==0
                    if image:
                        assert len(row)==4 and len(row[3])==L**2
                        assert set(row[3])<={'0','1'}
                    else:
                        assert len(row)==3
            assert all(row[:3] == [n,0,0] for row in frames[0][1:])
            print(group, L, width, beta, seed, frames[-1][0],
                  [round(v/n,5) for v in [frames[-1][1][0],*frames[-1][2][:2]]], flush=True)
            rows.append(dict(group=group,L=L,r=width,beta=beta,h=h,seed=seed,frames=frames))
        worker.stdin.close()
        assert worker.wait()==0
    return rows


def summarize(rows):
    summary = []
    for L,r,beta in sorted({(s['L'],s['r'],s['beta']) for s in rows if s['group']=='paired'}):
        cases = [s for s in rows if s['group']=='paired' and (s['L'],s['r'],s['beta'])==(L,r,beta)]
        control = [abs(s['frames'][-1][1][0]) for s in cases]
        match = [abs(s['frames'][-1][2][0]) for s in cases]
        align = [s['frames'][-1][2][1] for s in cases]
        def stats(nums):
            return [sum(nums)/(len(nums)*L**3),min(nums)/L**3,max(nums)/L**3]
        summary.append(dict(L=L,r=r,beta=beta,seeds=len(cases),
                            control=stats(control),match=stats(match),align=stats(align)))
    return summary


def main(record):
    here = Path(__file__).resolve().parent
    code = here/'layers.cpp'
    compiler = os.environ.get('CXX',shutil.which('clang++') or 'c++')
    env = dict(os.environ,CLANG_MODULE_CACHE_PATH=str(ROOT/'work'/'clang-cache'))
    (ROOT/'work').mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT/'work',prefix="layer-",ignore_cleanup_errors=True) as d:
        exe = Path(d)/'layers'
        subprocess.run([compiler,'-std=c++17','-O3','-Wall','-Wextra','-pedantic',
                        str(code),'-o',str(exe)],env=env,check=True)
        rows = collect(exe)
    data = dict(sources={f.name:hashlib.sha256(f.read_bytes()).hexdigest()
                         for f in (code,here/'layers.py')},
                frame_format="[proposals, control, field]. Each state is "
                             "[signed staggered sum, signed alignment, walls, optional middle slice].",
                statistic_order=["mean","minimum","maximum"], times=TIMES,
                paired_proposals=sum(s['frames'][-1][0] for s in rows if s['group']=='paired'),
                pilot_proposals=sum(s['frames'][-1][0] for s in rows if s['group']=='pilot'),
                summary=summarize(rows), rows=rows)
    text = json.dumps(data,indent=2,allow_nan=False)+"\n"
    target = ROOT/'runs'/'layers.json'
    print(data['paired_proposals'],'paired proposals')
    if record:
        path = ROOT/'work'/'layers.new'
        path.write_text(text)
        path.replace(target)
    elif text != target.read_text():
        raise AssertionError('The layer runs differ from the stored data')
    else:
        print('Byte-identical layer data')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record',action='store_true')
    main(parser.parse_args().record)

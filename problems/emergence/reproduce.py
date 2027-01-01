#!/usr/bin/env python3
"""Verification and replay for the five focused studies. No network or external data."""
import argparse,json,os,shutil,subprocess,sys,tempfile,importlib
from datetime import datetime
from pathlib import Path

root=Path(__file__).resolve().parent
os.chdir(root)
os.environ.pop('RUNS',None)
os.environ.pop('PYTHONOPTIMIZE',None)
os.environ.update(MPLBACKEND='Agg',MPL_IGNORE_SYSTEM_FONTS='1',MPLCONFIGDIR=str(root/'work/mpl'))
sys.path.insert(0,str(root/'src'))
from ledger import verify,sha
sources='variance rotation affine gramclock reorder buffer labelorder word even relay spin choice'.split()
binaries='variance variance affine affinegram reorder buffer label word even relay spin choice'.split()
cases=dict(enumerate(zip(sources,binaries),40))
titles='variance choice affine label relay'.split()
py=[sys.executable,'-B']
def checked(cmd,d=root):
    print('+',' '.join(cmd),flush=True)
    subprocess.run(cmd,cwd=d,check=True)
def read(f):return json.loads(f.read_bytes())
def record(i):
    matches=list(Path('runs').glob(f'{i}-*/receipt.json'))
    if len(matches)!=1:raise ValueError('Need one receipt for '+str(i))
    return matches[0].parent
def confirm(i):
    r=record(i);p=verify(r.name,True)
    start=read(r/'started.json');forecast=read(r/'forecast.json');receipt=read(r/'receipt.json')
    assert all(start[k]==receipt[k] for k in ('started','forecast'))
    assert set(f.name for f in r.iterdir())=={'forecast.json','receipt.json',*receipt['results']}
    stamps=[forecast['utc'],start['started']]
    if i==51:
        pilot,issued,future=[read(r/q) for q in ['pilot.json','issued.json','continued.json']]
        assert set(pilot['files'])=={f'summary{j:02d}.npz' for j in range(len(p['cells']))}
        assert set(issued['files'])=={'pilot.json','forecast.json','forecast_sets.npz'}
        for z in [pilot,issued]:
            for k,h in z['files'].items():assert sha(r/k)==h
        assert future['lock']==sha(r/'issued.json')
        stamps.extend([pilot['utc'],issued['utc'],future['utc']])
    stamps.append(receipt['finished'])
    times=list(map(datetime.fromisoformat,stamps));assert times==sorted(times)
    print('Verified',r.name,sha(r/'receipt.json'),flush=True)
def compile_one(k,base):
    checked([os.environ.get('CXX','c++'),'-std=c++17','-O3','-ffp-contract=off','src/'+k+'.cpp','-o','work/'+k],base)
def replay(ids):
    dest=Path(tempfile.mkdtemp(prefix='replay-',dir='work')).resolve()
    print('Replay directory',dest,flush=True)
    for sub in ['work','runs','notes']:(dest/sub).mkdir()
    shutil.copytree('src',dest/'src',ignore=shutil.ignore_patterns('__pycache__','*.pyc'))
    built=set()
    for i in ids:
        script,k=cases[i]
        if k not in built:compile_one(k,dest);built.add(k)
        call=py+['src/'+script+'.py']
        checked(call+['freeze'],dest)
        if i==46:checked(py+['src/label_checks.py'],dest)
        for stage in (['pilot','issue','future'] if i==51 else ['run']):checked(call+[stage],dest)
        extra={48:'reflection_report',49:'relay_report'}
        checked(py+['src/'+extra[i]+'.py'] if i in extra else call+['report'],dest)
    checked(py+['src/ledger.py'],dest)
def main():
    q=argparse.ArgumentParser(description=__doc__)
    q.add_argument('command',choices=['verify','test','audit','metrics','figures','paper','replay'])
    q.add_argument('ids',nargs='*',type=int)
    a=q.parse_args()
    if not __debug__:q.error('Run without -O')
    if a.command=='replay' and not a.ids:q.error('Choose trial numbers from 40 through 51.')
    ids=sorted(set(a.ids or cases))
    if set(ids)-set(cases):q.error('IDs must lie between 40 and 51')
    if a.command=='verify':
        if not a.ids:
            for line in Path('SHA256SUMS').read_text().splitlines():
                digest,filename=line.split('  ',1)
                if sha(filename)!=digest:raise ValueError('Changed or missing file '+filename)
        for i in ids:confirm(i)
        return
    Path('work').mkdir(exist_ok=True)
    if a.command=='test':
        for k in sorted(set(binaries)):compile_one(k,root)
        checked(py+['-m','unittest','discover','-s','tests','-v'])
    if a.command=='audit':checked(py+['src/focused_audit.py'])
    if a.command=='metrics':
        for i in ids:
            confirm(i)
            f=importlib.import_module({48:'reflection_report',49:'relay_report'}.get(i,cases[i][0]))
            (Path('work')/(record(i).name+'.json')).write_text(json.dumps(f.score(),allow_nan=False,indent=2)+'\n')
    if a.command=='figures':checked(py+['paper/focused_figures.py'])
    if a.command=='paper':
        location=(root/'work/latex').resolve();location.mkdir(exist_ok=True)
        os.environ.update(SOURCE_DATE_EPOCH='1798675200',FORCE_SOURCE_DATE='1')
        for t in titles:
            for _ in range(3):
                checked(['pdflatex','-no-shell-escape','-halt-on-error','-interaction=batchmode',
                       '-output-directory='+str(location),t+'.tex'],root/'paper')
            print('Matches reference PDF',t,sha(location/(t+'.pdf'))==sha(root/'output/pdf'/(t+'.pdf')),flush=True)
    if a.command=='replay':
        for i in ids:confirm(i)
        replay(ids)
if __name__=='__main__':main()

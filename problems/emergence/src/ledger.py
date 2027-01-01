"""Local, write-once forecasts. These hashes diagnose drift, not external time."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, platform, sys

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def now():
    return datetime.now(timezone.utc).isoformat(timespec='microseconds')

def encode(x):
    return (json.dumps(x,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()

def save(path,x):
    with Path(path).open('xb') as f:
        f.write(encode(x))
        f.flush()
        os.fsync(f.fileno())

def trial(name):
    return Path(os.environ.get('RUNS','runs'))/name

def freeze(name, spec, files):
    root=trial(name)
    if root.exists() and list(root.iterdir()):
        raise FileExistsError('Nonempty trial. Verify or use RUNS in a fresh location.')
    root.mkdir(exist_ok=True,parents=True)
    inputs={str(p):sha(p) for p in sorted(set(files+['src/ledger.py']))}
    save(root/'forecast.json',dict(id=name,utc=now(),spec=spec,inputs=inputs,
         env=[sys.version.split()[0],platform.system(),platform.machine()]))
    print(name, sha(root/'forecast.json'),len(encode(spec)),'spec bytes',flush=True)

def verify(name, final=False):
    root=trial(name)
    f=root/'forecast.json'
    a=json.loads(f.read_bytes())
    if a['id']!=name: raise ValueError('Wrong experiment')
    for p,h in a['inputs'].items():
        if sha(p)!=h: raise ValueError('Input drift: '+p)
    if final:
        r=json.loads((root/'receipt.json').read_bytes())
        if r['forecast']!=sha(f): raise ValueError('Forecast drift')
        if not a['utc']<=r['started']<=r['finished']: raise ValueError('Clock order')
        for p,h in r['results'].items():
            if sha(root/p)!=h: raise ValueError('Output drift: '+p)
    return a['spec']

def begin(name):
    spec=verify(name)
    root=trial(name)
    if any(p.name!='forecast.json' for p in root.iterdir()):
        raise FileExistsError('Check effects before retrying. No overwrites.')
    save(root/'started.json',dict(started=now(),forecast=sha(root/'forecast.json')))
    return root,spec

def finish(name):
    verify(name)
    root=trial(name)
    start=json.loads((root/'started.json').read_bytes())
    if sha(root/'forecast.json')!=start['forecast']: raise ValueError('Changed forecast')
    results={p.name:sha(p) for p in sorted(root.iterdir()) if p.name!='forecast.json'}
    save(root/'receipt.json',dict(**start,finished=now(),results=results))
    verify(name,True)
    print('verified',name,sha(root/'receipt.json'),flush=True)

if __name__=='__main__':
    for p in sorted(trial('').glob('*/forecast.json')):
        verify(p.parent.name, True)
        print(p.parent.name,'intact',sha(p))

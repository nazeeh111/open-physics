"""Re-run the numerical work in an isolated copy, without touching reference data.
Use --resume to re-use only outputs with matching source and output hashes.
For a strict same-machine bitwise comparison use --bitwise.
"""
import argparse, hashlib, json, math, os, platform, shutil, subprocess, sys, tempfile
from pathlib import Path
import numpy, scipy
ROOT=Path(__file__).resolve().parents[1]
STAGES=['thermal','design','trajectories','proof_checks','haah','tapes','compact',
        'quantum','tetra','exchange','imperfections','exact','relocation','four_signs','unresolved','bulk','reference','selector','windows','criterion','powers','basis','reversal','pins','polymer','transfer']
OUTPUT={'proof_checks':'identities'}
def sha(f): return hashlib.sha256(f.read_bytes()).hexdigest()
def check(a,b,p=''):
    if type(a)!=type(b):raise AssertionError((p,type(a),type(b)))
    if isinstance(a,dict):
        if set(a)!=set(b):raise AssertionError((p,set(a)^set(b)))
        return max([check(a[k],b[k],p+'/'+str(k)) for k in a]+[0])
    if isinstance(a,list):
        if len(a)!=len(b):raise AssertionError((p,len(a),len(b)))
        return max([check(x,y,p+'/'+str(i)) for i,(x,y) in enumerate(zip(a,b))]+[0])
    if isinstance(a,float):
        if not math.isfinite(a) or not math.isfinite(b) or not math.isclose(a,b,abs_tol=2e-9,rel_tol=2e-9):
            raise AssertionError((p,a,b))
        return abs(a-b)
    if a!=b:raise AssertionError((p,a,b))
    return 0

def write_record(path, value):
    """Replace metadata only when the complete JSON is ready."""
    raw = json.dumps(value, indent=2, allow_nan=False) + '\n'
    tmp = path.with_name(path.name + '.new')
    tmp.write_text(raw, encoding='utf8')
    tmp.replace(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--resume', action='store_true')
    parser.add_argument('--bitwise', action='store_true')
    parser.add_argument('--stage', choices=STAGES, action='append',
                        help='Also runs any earlier dependencies.')
    args = parser.parse_args()
    cache = ROOT/'work'/'replay'
    for d in ['runs','logs']:
        (cache/d).mkdir(parents=True,exist_ok=True)
    files = [f for f in sorted((ROOT/'src').iterdir()) if f.suffix in ('.py','.cpp')]
    system = dict(python=platform.python_version(), numpy=numpy.__version__,
                  scipy=scipy.__version__, os=platform.system(), machine=platform.machine())
    print(system, flush=True)
    env = dict(os.environ, QM_PYTHON=sys.executable, PYTHONPATH='')
    last = max(STAGES.index(x) for x in args.stage) if args.stage else len(STAGES)-1
    results = {}
    # No unchecked result enters the fresh folder. A stage never sees its own old
    # output, even on --resume. Prior good cache entries survive a failed stage.
    with tempfile.TemporaryDirectory(prefix='trial-',dir=cache,ignore_cleanup_errors=True) as d:
        trial = Path(d)
        for part in ('src','runs','work'):
            (trial/part).mkdir()
        for f in files+[ROOT/'run']:
            shutil.copy2(f, trial/f.relative_to(ROOT))
        hashes = {f.name: sha(trial/'src'/f.name) for f in files}
        sources = dict(driver=sha(Path(__file__)), runner=sha(trial/'run'), inputs=hashes)
        for name in STAGES[:last+1]:
            dest = trial/'runs'/(OUTPUT.get(name,name)+'.json')
            if dest.exists() or dest.is_symlink():
                raise RuntimeError('Unexpected pre-existing stage output '+dest.name)
            expected = ROOT/'runs'/dest.name
            cached = cache/'runs'/dest.name
            stamp = cache/'logs'/(name+'.json')
            key = dict(system=system, sources=sources, compiler=os.environ.get('CXX',''),
                       records={k:v['sha256'] for k,v in results.items()})
            old = json.loads(stamp.read_text()) if args.resume and stamp.is_file() else {}
            reused = (old.get('key') == key and cached.is_file() and
                      not cached.is_symlink() and old.get('sha256') == sha(cached))
            if reused:
                shutil.copyfile(cached,dest)
                if sha(dest) != old['sha256']:
                    raise RuntimeError('Cache changed while reading '+name)
                print('Already checked inputs and output for',name,flush=True)
            else:
                print('Recomputing',name,flush=True)
                log = cache/'logs'/(name+'.txt')
                with log.open('w') as out:
                    result = subprocess.run(['./run','src/'+name+'.py'],cwd=trial,env=env,
                                            stdout=out,stderr=subprocess.STDOUT)
                if result.returncode:
                    print(log.read_text()[-1800:])
                    raise SystemExit(result.returncode)
                if not dest.is_file() or dest.is_symlink():
                    raise RuntimeError('No fresh regular output for '+name)
            value = sha(dest)
            error = check(json.loads(expected.read_text()),json.loads(dest.read_text()))
            same = value == sha(expected)
            if args.bitwise and not same:
                raise AssertionError('Byte mismatch '+name)
            if not reused:
                pending = trial/('accepted-'+dest.name)
                shutil.copyfile(dest,pending)
                pending.replace(cached)
                write_record(stamp,dict(key=key,sha256=value))
            results[name] = dict(sha256=value, identical=same, max_abs_error=error)
            print(name,'byte-identical' if same else ('max absolute error '+str(error)),flush=True)
    report = dict(system=system, sources=sources, records=results)
    write_record(cache/'result.json',report)
    if not args.stage:
        write_record(ROOT/'runs'/'replay.json',report)


if __name__=='__main__':
    main()

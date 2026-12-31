"""Audit the original trees at the revisions in sources/PINS. No build or network."""
from pathlib import Path
from hashlib import sha256
import json
import sys

home = Path(__file__).resolve().parents[1]
root = Path(sys.argv[1]) if len(sys.argv) > 1 else home/'tmp'
for row in (home/'sources/PINS').read_text().splitlines():
    stem, repo, rev, code = row.split()
    tg = root/f'{stem}.tar.gz'
    if tg.is_file():
        if sha256(tg.read_bytes()).hexdigest() != code:
            raise ValueError(f"Archive changed {stem}, check tree independently")
    print(stem,repo,rev,flush=True)
oc = root/'october/submissions/openai-20261028'
def check(base, listed):
    for file, sha in listed.items():
        if not (base/file).resolve().is_relative_to(base.resolve()):
            raise ValueError(file)
        if sha256((base/file).read_bytes()).hexdigest()!=sha: raise ValueError(file)
    print(f"Checked {len(listed)} entries",flush=True)
for name, key in [('october-import','included'), ('review-imports','files'),('package-files',None)]:
    m = json.loads((oc/f'provenance/{name}.json').read_text())
    print(name)
    check(oc, {r['path']:r['sha256'] for r in m[key]} if key else m)
base=root/'november'
print('November supplied manifest')
check(base, {r.split(maxsplit=1)[1]: r.split()[0] for r in (base/'SOURCES.sha256').read_text().splitlines() if r.strip()})
for d in [oc/'submission',base/'lean']:
    print(d.name, 'Lean sources',sum(1 for _ in d.rglob('*.lean')), (d/'lean-toolchain').read_text().strip())
    print('mathlib',next(p['rev'] for p in json.loads((d/'lake-manifest.json').read_text())['packages'] if p['name']=='mathlib'))

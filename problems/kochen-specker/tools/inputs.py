"""Verify optional public data, or download just the named groups with --fetch.

Only pinned, size-checked, SHA-256 checked files are installed. No
external software is executed. Existing files must match byte for byte.
"""
from pathlib import Path
from hashlib import sha256
from urllib.request import urlopen
import argparse,contextlib,gzip,io,json,sys
if not __debug__:raise SystemExit("Use Python without -O")
sources=json.loads(Path('tools/inputs.json').read_text())
groups=sorted(set(v[0] for v in sources.values()))
def install(name,data):
    path=Path(name)
    if path.exists():assert path.read_bytes()==data, path
    else:
        path.parent.mkdir(parents=True,exist_ok=True)
        with path.open('xb') as f:f.write(data)
def obtain(group,fetch=False):
    assert group in groups
    for key,(tag,repo,sha,url,h,n) in sources.items():
        if tag!=group:continue
        p=Path(key)
        assert p.parts[0] in ('ref','scratch') and '..' not in p.parts
        if p.exists():data=p.read_bytes()
        elif fetch:
            link=f'https://raw.githubusercontent.com/{repo}/{sha}/{url}'
            print('Fetching',key,flush=True)
            with urlopen(link,timeout=120) as r:data=r.read(n+1)
        else:raise FileNotFoundError(f'{key} is absent. Supply the pinned file or use --fetch {group}.')
        assert len(data)==n and sha256(data).hexdigest()==h,key
        install(key,data)
    if group=='order28':
        p='ref/sources/data_order28_candidates.g6'
        d=gzip.decompress(Path(p+'.gz').read_bytes())
        assert sha256(d).hexdigest()=='06de20bd8a5551fd5c784ae271e9b1f2ecdeb7c4a62b8c1abe811dcee6586edc'
        install(p,d)
    if group=='history':
        data=Path('ref/sources/writeup_literature.md').read_bytes().splitlines()
        four=b''.join(s.strip()+b'\n' for s in data[323:327])
        assert sha256(four).hexdigest()=='fe86b8ebe9434cc8c9bfdb60634e73bc076e0a3fd3bdd4f11e0190a6b3af72ec'
        install('ref/library/four.g6',four)
    if group=='catalogue':
        sys.path.insert(0,'src')
        from collect import catalogue
        rows=io.StringIO();index=io.StringIO()
        with contextlib.redirect_stdout(index):
            for name,i,s in catalogue():print(name,i,s,sep='\t',file=rows)
        install('ref/library/recovered.tsv',rows.getvalue().encode('ascii'))
        install('ref/library/index.txt',index.getvalue().encode('ascii'))
        from targets import targets
        from graphs import encode
        selected=targets()
        assert len(selected)==60
        install('cert/library/plan60.g6',''.join(encode(g)+'\n' for g in selected).encode('ascii'))
    print('Verified',group,flush=True)
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--fetch',action='store_true',help='Download missing public inputs')
    a.add_argument('group',nargs='+',choices=groups+['all'])
    args=a.parse_args()
    for g in groups if 'all' in args.group else dict.fromkeys(args.group):obtain(g,args.fetch)

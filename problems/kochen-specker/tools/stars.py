"""Check all multiple threefold rays at order 26 with twelve bases."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import json
import subprocess
import sys

import isolation
import pentagons
import twelve

if not __debug__ or sys.byteorder!='little':
    raise SystemExit("Enable assertions and use a little-endian machine.")

FIELDS=('words','signs','frame','projection','side','blocker')


def select(rows,deferred):
    cases={}
    histogram=Counter()
    observed=set()
    pent=[]
    for original in rows:
        kind,n,t,k,*labels=original.split()
        k=int(k)
        assert (kind,n,t)==(b'H',b'26',b'12') and len(labels)==12
        assert 1<=k<=7962 and k not in observed
        observed.add(k)
        B=[int(w,16) for w in labels]
        assert len(set(B))==12 and all(0<w<1<<26 and w.bit_count()==3 for w in B)
        degree=[sum(w>>i&1 for w in B) for i in range(26)]
        assert min(degree)>=1
        if pentagons.basis_shape(B):pent.append(k)
        repeats=sum(1<<i for i,d in enumerate(degree) if d>1)
        isolated=sum(not w&repeats for w in B)
        assert (isolated>=3)==(k<=120)
        if isolated>=3:continue
        if max(degree)>=4:
            histogram['four or more']+=1
            continue
        stars=degree.count(3)
        histogram[stars]+=1
        if stars>=2:cases[k]=original
    assert observed==deferred and len(observed)==1482
    assert pent==[141]
    assert histogram=={0:326,1:818,2:248,3:3,'four or more':9}
    assert len(cases)==251
    return cases


def directory(prior=False):
    deferred,initial=twelve.check(0,prior)
    record=json.loads(Path('cert/isolation.json').read_text())
    assert isolation.identity(0,initial)==record['0'] and initial['geometry']==0
    rows=twelve.files(0)[1].read_bytes().splitlines(keepends=True)
    cases=select(rows,deferred)
    print("All 1,482 directory rows identified. The two pentagons occur at 141.")
    print("After the isolated cases, 9 rows have multiplicity at least four.")
    print("Rows with zero, one, two or three triple rays",326,818,248,3,flush=True)
    return cases


def damaged(reader,payload,path):
    import resource
    def no_core():
        resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    raw=gzip.decompress(path.read_bytes())
    assert len(raw)>=8
    with TemporaryDirectory(dir='scratch',ignore_cleanup_errors=True) as place:
        p=Path(place)/'negative.gz'
        for data in (raw[:-4],raw+bytes(4),b'\xfd\xff\xff\xff',b'\xfe\xff\xff\xff',
                     b'\x01\0\0\0',b'\0\0\0\x90'):
            p.write_bytes(gzip.compress(data,mtime=0))
            trial=subprocess.run([reader,p],input=payload,capture_output=True,preexec_fn=no_core)
            assert trial.returncode!=0
        p.unlink()
    print("Rejected six altered or unfinished streams.",flush=True)


def leaf(i,row,reader,path):
    stamp=sha256(path.read_bytes()).digest()
    data=subprocess.check_output([reader,path],input=row)
    idx,*counts=map(int,data.split())
    assert idx==i and len(counts)==len(FIELDS)
    h=sha256()
    size=0
    with gzip.open(path,'rb') as f:
        while block:=f.read(1<<18):
            h.update(block)
            size+=len(block)
    assert size==4*counts[0] and stamp==sha256(path.read_bytes()).digest()
    return dict(zip(FIELDS,counts),sha256=h.hexdigest())


def verify(reader,make,prior=False):
    cases=directory(prior)
    recorded=json.loads(Path('cert/stars.json').read_text())
    assert {str(i) for i in cases}==set(recorded)
    totals=Counter()
    tested=False
    for j,i in enumerate(sorted(cases),1):
        row=cases[i]
        path=make(i,row)
        item=leaf(i,row,reader,path)
        assert item==recorded[str(i)],i
        if not tested and 5<=item['words']<=100:
            damaged(reader,row,path)
            tested=True
        totals.update({name:item[name] for name in FIELDS})
        if j%50==0:print("Replayed",j,"cases",flush=True)
    assert tested
    assert totals==dict(words=11398922,signs=1659149,frame=0,projection=396981,
                        side=366260,blocker=1861622)
    print("Verified all",len(cases),"cases",dict(totals))

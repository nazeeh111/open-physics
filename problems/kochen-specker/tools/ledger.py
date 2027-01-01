"""Independent replay of the recorded exclusions in the complex 24-26 archive.

We work directly with the graph masks in the selected files. No
archive program is run. This does not certify edges omitted in the search.
"""
import csv,hashlib,io,json,sys,zipfile
from pathlib import Path
from collections import Counter,defaultdict
from itertools import combinations
if not __debug__:raise SystemExit('Do not use -O')
root=Path('ref/zch')
base=root/'preservation'
pool=base/'KS26/analysis/base'
def inventory():
    table={entry['path']:entry for entry in csv.DictReader((root/'docs/files.csv').open(encoding='utf-8-sig'))}
    for f in [base/'KS-audit-inputs.zip',base/'KS2425/excluded_graphs.jsonl',base/'jobs26.csv',base/'graphs26.csv',pool/'cluster.zip',pool/'proofs-7530.json',base/'KS26/open9/certificates.json']:
        row=table[str(f.relative_to(root))]
        assert int(row['bytes'])==f.stat().st_size and row['sha256']==hashlib.sha256(f.read_bytes()).hexdigest(),f
def pair(i,j):return (i,j) if i<j else (j,i)
def phase(terms,A):
    # arg det(a,i,j) - arg det(i,j,b) + arg <a,b> is zero mod 2*pi.
    w=defaultdict(int)
    odd=0
    for a,i,j,b,m in terms:
        assert type(m)==int and 0<=min(a,i,j,b)<=max(a,i,j,b)<len(A)
        assert a!=j and i!=b and (A[a]>>i)&(A[i]>>j)&(A[j]>>b)&1
        for x,y,z,k in ((a,i,j,m),(i,j,b,-m)):
            v=tuple(sorted((x,y,z)))
            w[v]+=k
            if v not in ((x,y,z),(y,z,x),(z,x,y)):odd^=k&1
        if a!=b:w[pair(a,b)]+=m if a<b else -m
    assert odd and not any(w.values())
def lengths(terms,A):
    # Sum the log identities with their given integer multipliers.
    cos=defaultdict(int);sin=defaultdict(int)
    for a,i,j,b,m in terms:
        assert type(m)==int and 0<=min(a,i,j,b)<=max(a,i,j,b)<len(A)
        assert a!=j and i!=b and (A[a]>>i)&(A[i]>>j)&(A[j]>>b)&1
        if a!=b:cos[pair(a,b)]+=m
        for u,v in [(a,j),(i,b)]:
            if not A[u]>>v&1:sin[pair(u,v)]-=m
    assert not any(cos.values()) and any(sin.values())
    assert min(sin.values())>=0 or max(sin.values())<=0
    for (u,v),c in sin.items():
        if c:
            assert any((A[u]>>i)&1 and i!=v and (A[i]&A[v]&~(1<<u)) for i in range(len(A)))
def rank(pf,h):
    # Each mask marks the indices of bases containing its vertex.
    assert len(pf['plus'])==len(set(pf['plus']))==9
    A=h['adj'];S=h['masks'];assert len(S)==26 and all(0<s<1<<17 for s in S)
    t=[0]*26
    for k in range(17):
        B=[i for i,s in enumerate(S) if s>>k&1]
        assert len(B)==3 and all((A[i]>>j)&1 for i,j in combinations(B,2))
        for i in B:t[i]+=1 if k in pf['plus'] else -1
    target=[0]*26
    x,y,z=[pf[k] for k in 'xyz']
    assert len({x,y,z})==3 and 0<=min(x,y,z)<=max(x,y,z)<26
    target[x]=target[y]=2;target[z]=-1
    assert t==target
def graph(p,n,rankpf=None):
    a=p['adj']
    assert len(a)==n
    for i,m in enumerate(a):
        assert 0<=m<1<<n and not m>>i&1
        while m:
            j=(m&-m).bit_length()-1;m&=m-1
            assert a[j]>>i&1
    k=p['kind']
    if k=='phase':phase(p['terms'],a)
    elif k=='log':lengths(p['terms'],a)
    else:
        assert k=='OPEN' and rankpf
        rank(rankpf,p);k='rank'
    if '--emit' in sys.argv:
        s=''.join(str((a[j]>>i)&1) for j in range(n) for i in range(j))
        s+='0'*(-len(s)%6)
        print(chr(n+63)+''.join(chr(int(s[i:i+6],2)+63) for i in range(0,len(s),6)),file=output)
    return k
def first(archive):
    seen=defaultdict(set);records=Counter();unique=Counter()
    def add(p,n):
        k=graph(p,n);row=tuple(p['adj'])
        if row not in seen[n]:unique[n,k]+=1
        records[n,k]+=1;seen[n].add(row)
    for p in map(json.loads,(base/'KS2425/excluded_graphs.jsonl').open()):add(p,len(p['adj']))
    for n in [24,25]:
        arc=zipfile.ZipFile(io.BytesIO(archive.read(f'results-{n}.zip')))
        assert json.loads(arc.read('open.json'))==[]
        jobs=set()
        for row in csv.DictReader(io.StringIO(arc.read('summary.csv').decode())):
            total=Counter()
            for part in range(int(row['shards'])):
                name=f"{row['case']}-{part:03d}.json"
                assert name not in jobs;jobs.add(name)
                t=json.loads(arc.read(name))
                _,case,b,depth,s,k=t['header']
                assert (case,b,s,k)==(row['case'],int(row['bases']),int(row['shards']),part)
                for p in t['proofs']:add(p,n);total[p['kind']]+=1
            assert sum(total.values())==int(row['graphs']) and total['phase']==int(row['phase']) and total['log']==int(row['log'])
        assert jobs=={v for v in arc.namelist() if v.startswith('c') and v.endswith('.json')}
        print('order',n,'checked',len(jobs),'checkpoint files',flush=True)
    assert len(seen[24])==2 and len(seen[25])==970 and sum(records.values())==980
    print('checked occurrences',records,'unique labelled',unique,flush=True)
def last(archive):
    ranks={r['index']:r for r in json.loads((base/'KS26/open9/certificates.json').read_text())}
    assert len(ranks)==9
    z=zipfile.ZipFile(pool/'cluster.zip')
    table=defaultdict(dict)
    for r in csv.DictReader((base/'graphs26.csv').open()):
        t=table[r['file']];idx=int(r['position']);assert idx not in t
        t[idx]=r
    assert len(table)==869 and len({(r['b'],r['structure']) for t in table.values() for r in t.values()})==504
    used=set();parts=defaultdict(set);stats=Counter();seen=set();group=Counter()
    for ct,row in enumerate(csv.DictReader((base/'jobs26.csv').open()),1):
        f=row['file'];assert f not in used;used.add(f)
        kk=tuple(int(row[k]) for k in ['b','start','rows','depth','parts','part'])
        b,start,num,d,p,q=kk;assert 0<=q<p and num>0
        assert q not in parts[kk[:-1]];parts[kk[:-1]].add(q)
        if f=='proofs-7530.json':
            assert (b,start,q)==(12,7530,0)
            saved=json.loads((pool/f).read_text())
        else:
            obj=json.loads((archive if f=='7823-0.json' else z).read(f))
            assert tuple(obj['key'][1:])==kk
            saved=obj['graphs']
        listing=table.pop(f,{})
        assert len(listing)==len(saved)==int(row['total'])
        cnt=Counter()
        for pos,g in enumerate(saved):
            r=listing[pos]
            assert g['index']==int(r['structure']) and start<=g['index']<start+num
            assert (int(r['b']),int(r['job_start']),int(r['part']),r['source'])==(b,start,q,row['source'])
            adj=tuple(g['adj']);assert adj not in seen;seen.add(adj)
            degrees=[v.bit_count() for v in adj]
            assert sum(degrees)==2*int(r['edges']) and min(degrees)==int(r['min_degree'])
            try:k=graph(g,26,ranks.get(g['index']))
            except Exception:print('Problem',f,pos,g['index'],flush=True);raise
            assert k==r['certificate']
            if k=='rank':del ranks[g['index']]
            else:assert len(g['terms'])==int(r['terms'])
            cnt[k]+=1;stats[k]+=1
        for k in ('phase','log','rank'):assert cnt[k]==int(row[k])
        if q==0:group[b]+=num
        if ct%5000==0:print('checked',ct,'jobs',stats,flush=True)
    assert not table and not ranks and ct==29367 and len(seen)==25114
    assert len(set(z.namelist()))==len(z.namelist())
    assert {x for x in z.namelist() if x.endswith('.json')}==used-{'7823-0.json','proofs-7530.json'}
    for (b,s,n,d,p),actual in parts.items():assert actual==set(range(p))
    for b in group:
        endpoint=0
        for start,rows in sorted((s,n) for j,s,n,d,p in parts if j==b):
            assert start==endpoint
            endpoint+=rows
        assert endpoint==group[b]
    assert sum(group.values())==50603428 and stats=={'phase':24991,'log':114,'rank':9}
    print('checked',ct,'jobs across',sum(group.values()),'input rows and',sum(stats.values()),'outputs',stats)
    print('The logs cover the listed ranges. Internal pruning and the input list need separate justification.')
if __name__=='__main__':
    inventory()
    if '--emit' in sys.argv:output=open('scratch/zch.g6','w')
    with zipfile.ZipFile(base/'KS-audit-inputs.zip') as a:
        first(a)
        if '--early' not in sys.argv:last(a)
    if '--emit' in sys.argv:output.close()

"""Link deferred trace leaves to the independent SAT and geometry checkers."""
from pathlib import Path
from collections import Counter
import contextlib,io,hashlib,json,os,re,subprocess,sys
import sparse,replay
if not __debug__:raise SystemExit("Assertions required")
def mask(n,b,w):
    k=int(w,16);assert 0<k<1<<n and k.bit_count()==3
    return k
def roots(n,t):
    job=f'n{n}b{t}'
    folder=Path('cert/cubes')/job
    main=folder/'main.gz'
    a=replay.inventory()
    want=replay.euler(a,26)[n,t]
    hashBefore=replay.digest(main)
    cmd=[replay.Program,str(n),replay.Directory,str(t),str(t),'0','1',main,replay.Inventory]
    v=subprocess.run(cmd,env=dict(os.environ,ORDER='1'),text=True,capture_output=True)
    assert v.returncode in (0,2),v.stderr[-500:]
    log=v.stderr.splitlines()
    assert log[0]=='Basis inventory '+replay.InventoryHash
    if v.returncode==0:assert log.pop().startswith('END ')
    m=re.fullmatch(r'T(\d+) universe (\d+) checked (\d+) steps (\d+) parity (\d+) frame (\d+) outputs (\d+) missing (\d+) seconds [0-9.]+',log[-1])
    assert m,log[-1]
    layer,total,size,steps,parity,frame,emitted,holes=map(int,m.groups())
    assert total==size==want and layer==t and (v.returncode==2)==bool(holes)
    assert replay.digest(main)==hashBefore
    deferred={};lines=[]
    for line in v.stdout.splitlines():
        k,N,T,i,*V=line.split()
        i=int(i)
        assert int(N)==n and int(T)==t and 1<=i<=want
        if k=='C':
            assert len(V)==n
            lines.append(line)
        else:
            assert k=='H' and len(V)==t and i not in deferred
            blocks=[mask(n,t,w) for w in V]
            single=[x for x in blocks if sum(bool(x&y) for y in blocks)==1]
            rotate=3*len(single)
            assert single==[7<<(3*q) for q in range(len(single))]
            bits=(1<<rotate)-1
            pending=[(x>>rotate)|((x&bits)<<(n-rotate)) for x in blocks if x not in single]
            deferred[i]=(n,pending+[x<<(n-rotate) for x in single])
    assert len(deferred)==holes and len(lines)==emitted
    print(job,'verified trace',total,'roots',steps,'words',holes,'deferred',emitted,'other graphs',flush=True)
    return folder,hashBefore,deferred,lines
def verify(n,t,part=0,parts=1,resume=False):
    folder,main,deferred,original=roots(n,t)
    assert 0<=part<parts
    if parts==1 and not resume:assert set(p.name for p in folder.glob('r*.gz'))=={f'r{i}.gz' for i in deferred}
    stepdir=Path('results/checked')/f'n{n}b{t}'
    stepdir.mkdir(exist_ok=True)
    tool={p:replay.digest(Path('tools')/p) for p in ('sparse.py','cubes.py')}
    pending=[]
    data={'n':n,'t':t,'part':part,'parts':parts,'basis':replay.InventoryHash,'trace':main,'proofs':{},'leaves':[]}
    leaves=list(original) if not part else []
    for i,pair in deferred.items():
        if i%parts!=part:continue
        f=folder/f'r{i}.gz'
        s=io.StringIO()
        if resume and not f.is_file():
            pending.append(i)
            continue
        digest=replay.digest(f)
        record=stepdir/f'{i}.json'
        claim={'root':list(pair),'proof':digest,'checker':tool}
        if resume and record.exists() and json.loads(record.read_text())['claim']==claim:
            s.write(json.loads(record.read_text())['out'])
        else:
            with contextlib.redirect_stdout(s):sparse.run(f,pair)
            assert replay.digest(f)==digest
            record.write_text(json.dumps(dict(claim=claim,out=s.getvalue()))+'\n')
        data['proofs'][i]=digest
        for ln in s.getvalue().splitlines():
            k,N,T,key,*a=ln.split()
            assert k=='C' and int(N)==n and int(T)==t and len(a)==n
            leaves.append(' '.join((k,N,T,str(i),*a)))
        print('RUP',i,'passed, exposed',len(s.getvalue().splitlines()),flush=True)
    if pending:
        print('PENDING',len(pending),'of',len(deferred),'roots, including',pending[:4])
        return 2
    data['leaves']=leaves
    path=Path('results/checked')/f'n{n}b{t}-{part}-{parts}.json'
    path.write_text(json.dumps(data,indent=1)+'\n')
    print('END',len(data['proofs']),'SAT cases verified;',len(leaves),'obligations require geometry',flush=True)

def summarize(n,t,parts):
    folder,main,deferred,original=roots(n,t)
    todo=[];seen=set()
    for j in range(parts):
        f=Path('results/checked')/f'n{n}b{t}-{j}-{parts}.json'
        d=json.loads(f.read_text())
        assert (d['n'],d['t'],d['part'],d['parts'],d['basis'],d['trace'])==(n,t,j,parts,replay.InventoryHash,main)
        for key,h in d['proofs'].items():
            i=int(key);assert i not in seen and i%parts==j and h==replay.digest(folder/f'r{i}.gz')
            seen.add(i)
        todo+=d['leaves']
    assert seen==set(deferred) and todo[:len(original)]==original
    assert set(p.name for p in folder.glob('r*.gz'))=={f'r{i}.gz' for i in deferred}
    assert not todo,('Need extra geometry',len(todo))
    print('END trace and archived verification receipts for',len(seen),'deferred cases agree. No open leaves.')
if __name__=='__main__':
    if sys.argv[1]=='--summary':summarize(*map(int,sys.argv[2:]))
    elif sys.argv[1]=='--resume':raise SystemExit(verify(*map(int,sys.argv[2:]),resume=True))
    else:verify(*map(int,sys.argv[1:]))

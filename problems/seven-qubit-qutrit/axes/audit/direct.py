"""An independent direct signed expansion backed by direct.cpp."""
import subprocess,sys,hashlib,tempfile
from pathlib import Path
def emit(info,exe):
    p=subprocess.Popen([exe],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    digest=hashlib.sha256()
    def send(v):
        assert all(type(x) is int for x in v)
        line=(' '.join(map(str,v))+'\n').encode()
        digest.update(line)
        p.stdin.write(line)
    L=info['negative'];coeff=info['coeff']
    assert type(L)is int and L>0
    send([L,len(coeff)]);send(coeff)
    allblocks=0
    for h,(k,g) in enumerate(info['forms']):
        send([k,len(g)])
        for a,x in g:send(a+[x])
        groups=[(shape,t,V) for i,shape,t,V in info['tests'] if i==h]
        send([len(groups)]);allblocks+=len(groups)
        for shape,t,V in groups:
            send(t+sum(shape,[])+[len(V[0]),len(V)])
            for u in V:
                assert len(u)==len(V[0])
                send(u)
    p.stdin.close()
    assert allblocks==len(info['tests']) and len(info['forms'])==6
    print('input',digest.hexdigest(),flush=True)
    out=[];H=hashlib.sha256();m=256*36*32*120*48*2;total=0
    for line in p.stdout:
        H.update(line)
        x,n=map(int,line.split())
        assert n>0 and not m%n
        total+=x*x*(m//n)
        out.append(x)
    assert p.wait()==0 and len(out)==23637
    print('weight',m,'residual',total,'digest',H.hexdigest(),flush=True)
    assert total==info['squared'] and total<198*m*L**2
    assert H.hexdigest()=='1204b4c45080550773f1cce98a2021a3e3807d08d5bab5076f37ce84a1398030'
    print('Signed coefficient list and squared estimate verified.')

def compare_rows(five,exe):
    # The two generators represent an equation by the full ordered list
    # of coordinate indices and signed integer coefficients.
    raw=five.variables()
    assert len(raw[1])==23637 and len(raw[2])==9102
    h=hashlib.sha256()
    counts={}
    with subprocess.Popen([exe,'check'],stdout=subprocess.PIPE) as p:
        try:
            for (kind,eq),line in zip(five.equations(*raw),p.stdout,strict=True):
                counts[kind]=counts.get(kind,0)+1
                expected=''.join(f'{i},{a} ' for i,a in eq)+'\n'
                if expected.encode()!=line:raise ValueError((kind,counts[kind]))
                h.update(line)
            assert p.wait()==0
        finally:
            if p.poll() is None:p.terminate()
    assert counts=={'kl':21293,'alt':21327,'row':385,'pure':7474}
    assert h.hexdigest()=='125cc3bdc5462be998a1e714cc530a55a6d38016cbfc76e5d9c9e92d2468bb9d'
    print('All',sum(counts.values()),'equations agree',h.hexdigest(),flush=True)

def run():
    root=Path(__file__).resolve().parent
    sys.path.insert(0,str(root.parent/'checks'))
    import five
    d=five.load()
    assert [five.ax.logical(k,g) for k,g in d['forms']]==[81,9,1,8,54,47]
    with tempfile.TemporaryDirectory() as folder:
        exe=str(Path(folder)/'direct')
        subprocess.run(['c++','-std=c++17','-O3','-ftrapv',str(root/'direct.cpp'),'-o',exe],
                       check=True)
        compare_rows(five,exe)
        emit(d,exe)

if __name__=='__main__':
    if not __debug__:raise ValueError('Run Python without -O')
    run()

"""Run the second integer expansion and compare signed coefficients."""
from pathlib import Path
import hashlib,json,os,subprocess,sys,tempfile

ROOT=Path(__file__).resolve().parents[1]
CHECKS=ROOT/'checks'
sys.path.insert(0,str(CHECKS))
import third,fourth,run

def load(name):
    return run.load(name)
def tokens():
    pairs=load('pairs')
    yield len(pairs)+2
    for q in pairs:
        yield from (2,q['order'],q['m'],q['b'],q['den'],len(q['linear']))
        for (m,i,j,x,z,t),w in q['linear']:yield from (t,w,m,i,j,x,z,0,0)
        yield len(q['rays'])
        for (t,V),d in q['rays']:
            yield from (t,d,len(V))
            for row in V:yield from row
    q=load('third')
    yield from (3,3,7,'022',q['constant'],len(q['rows']))
    for (t,*h),d in q['rows']:
        if t in ('K','T','P'):h[0]=(1<<h[0])-1
        yield from (0 if t=='T'else t,d,*h)
    yield len(q['tests'])
    for t,V,d in q['tests']:
        yield from (t,d,len(V))
        for row in V:yield from row
    q=load('fourth')
    yield from (3,4,4,'013',q['constant'],len(q['rows']))
    for line,d in q['rows']:
        t,*h=line.split()
        yield from (t,d,*h)
    yield len(q['tests'])
    for t,V,A in q['tests']:
        yield from (t,len(V),len(A))
        for row in V:yield from row
        for row in A:yield from row
def stream():
    return (' '.join(map(str,tokens()))+'\n').encode()
def parse(raw):
    def number(d):
        t=0
        for z in reversed(d):t=10**8*t+z
        return t
    inp=iter(raw.splitlines())
    count=0;rows={}
    for line in inp:
        d,o,m,total,n=map(int,line.split())
        if d==2:
            assert n==0 and total>0
            count+=1
            continue
        assert d==3 and o not in rows and m==(7 if o==3 else 4)
        H={}
        for _ in range(n):
            a=list(map(int,next(inp).split()));val=number(a[6:]);t=a[:6]
            if o==3:q=min(third.orbit(third.ID(third.poly(t))))
            else:
                c=fourth.key(fourth.triple(*t[:3])+8*fourth.triple(*t[3:]))
                q,=fourth.collapse({c:1})
            assert q not in H and val
            H[q]=val
        rows[o]=H
        print('Expansion',d,o,'classes',total,'nonzero',len(H),flush=True)
    assert count==9 and set(rows)=={3,4}
    print('Two-copy identities',count,flush=True)
    return rows
def comparable(x):
    return sorted((int(k),int(v))for k,v in x.items()if v)
def sha(x):
    return hashlib.sha256(json.dumps(comparable(x),separators=(',',':')).encode()).hexdigest()
def compare(out,primary):
    for j,v in out.items():
        assert comparable(v)==comparable(primary[j]),j
        print('All signed entries agree',j,sha(v),flush=True)
def calculate(exe):
    raw=stream()
    print('Stream',hashlib.sha256(raw).hexdigest(),flush=True)
    ans=subprocess.run([str(Path(exe).resolve())],input=raw,stdout=subprocess.PIPE,check=True)
    return parse(ans.stdout)
def independent():
    with tempfile.TemporaryDirectory()as folder:
        exe=Path(folder)/'expand'
        subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O3',
                        str(Path(__file__).with_name('expand.cpp')),'-o',str(exe)],check=True)
        return calculate(exe)
def main():
    assert __debug__
    other=independent()
    base={3:third.check(run.locate('third')),4:fourth.check(run.locate('fourth'))}
    compare(other,base)
if __name__=='__main__':main()

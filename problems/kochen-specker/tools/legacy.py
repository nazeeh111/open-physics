"""Check two realisations over Q(sqrt(6)) from integer pairs and reconstruct graph6."""
import hashlib,itertools,json
from pathlib import Path
def validate(rays,marked):
    # Each coordinate is a+b*sqrt(6), represented by [a,b].
    def mul(X,Y):
        a,b=X;c,d=Y
        return a*c+6*b*d,b*c+a*d
    assert len(rays)==14 and all(len(v)==3 and any(x!=[0,0] for x in v) for v in rays)
    assert all(len(v)==2 and all(type(k)==int for k in v) for r in rays for v in r)
    def orth(i,j):
        u,v=rays[i],rays[j]
        assert any(mul(u[x],v[y])!=mul(v[x],u[y]) for x,y in [(0,1),(1,2),(2,0)])
        return all(sum(z)==0 for z in zip(*(mul(x,y) for x,y in zip(u,v))))
    E={(i,j) for i,j in itertools.combinations(range(14),2) if orth(i,j)}
    T={z for z in itertools.combinations(range(14),3) if all(e in E for e in itertools.combinations(z,2))}
    assert all(i not in marked or j not in marked for i,j in E)
    assert all(len(marked.intersection(z))==1 for z in T)
    s=''.join('1' if (i,j) in E else '0' for j in range(14) for i in range(j))
    s+='0'*(-len(s)%6)
    code=chr(63+14)+''.join(chr(63+int(s[i:i+6],2)) for i in range(0,len(s),6))
    return code,len(E),len(T)
def main():
    if not __debug__:raise SystemExit('Use Python without -O')
    f=Path('ref/library/min.g6').read_bytes()
    assert hashlib.sha256(f).hexdigest()=='f1b7a684b0a311f83ed039d9687c1f3993a180c1ee1aa9f9c0cc9cf8bbba689b'
    for j,marks in [(622,{2,4,9}),(713,{0,1,2,3})]:
        rays=json.loads(Path(f'cert/library/real{j}.json').read_text())
        code,n,t=validate(rays,marks)
        assert code==f.splitlines()[j-1].decode()
        print('row',j,code,'14 distinct real rays,',n,'edges,',t,'triples, colourable')
if __name__=='__main__':main()

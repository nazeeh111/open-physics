"""Subsets of H of size at most 23, and four surviving new rays."""
from collections import Counter
from itertools import combinations
import lzma,subprocess,re,sys,hashlib
from outercheck import H,X,rows,BASE
from shellhost import orth,plane
from shells import orbit
from left6 import shifts,image,check
if not __debug__:raise SystemExit("Enable assertions.")
def small23():
    P=sorted({orbit(v) for v in combinations(H,2)})
    I={H.index(orbit([v])[0]) for v in H}
    wanted={('yes',i) for i in I}|{('hit',j) for j in range(len(P))}
    data=[]
    for (t,i),proof in rows('restrictions'):
        if t=='supply':continue
        wanted.remove((t,i))
        key=(i,) if t=='yes' else tuple(map(H.index,P[i]))
        m=sum(1<<v for v in key)
        data.append((key,H,23,m if t=='yes' else 0,m if t=='hit' else 0,proof))
    assert not wanted
    records=check(data)
    fixed=set();pair=set()
    for key,m in records:
        assert all(m>>i&1 for i in key)
        for p in shifts():
            k=tuple(sorted(p[i] for i in key));q=image(m,p)
            if len(k)==1:fixed.add((k[0],q))
            else:pair.add((k,q))
    assert not any(i!=j and (m|n).bit_count()<=23 for (i,m),(j,n) in combinations(fixed,2))
    assert not any(i!=j and (m|n).bit_count()<=23 for (i,m),(j,n) in combinations(pair,2))
    # Any unavoidable pair that coexists with a forced zero has that zero
    # as its normal. Thus a new ray cannot block both of them.
    count=0
    for (z,q) in fixed:
        for (i,j),m in pair:
            if (q|m).bit_count()<=23:
                assert plane(H[i],H[j])==H[z]
                count+=1
    assert max(sum(orth(v,u) for u in H) for v in X if v not in H)==3
    print(len(fixed),"zero records",len(pair),"pair records",count,"compatible pairs of records")
    print("Through 23 there is at most one of each, and if both occur the normal is the fixed zero.")
def four():
    r=subprocess.run(['scratch/outer4all'],capture_output=True,check=True)
    print(r.stderr.decode(),end='')
    groups=r.stdout.splitlines()
    assert len(groups)==75 and len(set(groups))==75
    print("Position SHA256",hashlib.sha256(r.stdout).hexdigest(),flush=True)
    data=bytearray()
    with lzma.open(BASE/'common4.xz','rb') as f:
        for i,group in enumerate(groups,1):
            g=list(map(int,group.split()));assert len(g)==12
            data.extend(b'53 23 -1\n')
            for x,y,z in H:data.extend(f"{x} {y} {z}\n".encode())
            data.extend(group+b'\n')
            row=f.readline();assert row==f'G {i}\n'.encode()
            while True:
                assert row
                data.extend(row)
                if row.startswith(b'E '):break
                row=f.readline()
        assert not f.read()
    test=subprocess.run(['scratch/groups'],input=data,capture_output=True,check=True)
    assert re.fullmatch(rb'END 75 sets \d+ blocks \d+ lists \d+ peak\n',test.stdout)
    print(test.stdout.decode(),end='')
    print("At most one forced mark through 27 with all four new positions retained.")
if __name__=="__main__":
    if '--four' not in sys.argv:small23()
    if '--first' not in sys.argv:four()

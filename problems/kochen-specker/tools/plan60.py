"""Check the 60 publicly specified generation patterns against the recovered graphs."""
from pathlib import Path
from collections import Counter
import hashlib,re,json
from catalogue import catalogue
from lib_check import verify
from check import decode
if not __debug__:raise SystemExit("Assertions required")
def idcode(G):
   # Greedy numbering used by the upstream search plan. Only for matching
   # labels. A search signature is not used as a proof of any obstruction.
   P=[];left=set(range(len(G)))
   while left:
       x=min(left,key=lambda i:(-len(G[i]-left),-len(G[i]),i))
       P.append(x);left.remove(x)
   H=[{P.index(w) for w in G[i]} for i in P]
   n=2166136261
   for y in H:n=((n^sum(1<<v for v in y))*16777619)%(1<<32)
   return n,H
def check():
    src=Path('ref/sources')
    code=(src/'kbH.cpp').read_text()
    options=(src/'conf.sh').read_text()
    assert all(s in options for s in ('-QT','-Q 20','-G '))
    m=re.findall(r'else if \(tuned\) top = \{([^}]+)\}',code)
    assert len(m)==1
    ids=[int(s) for s in m[0].split(',')]
    orig=Path('ref/library/recovered.tsv').read_text().splitlines()
    assert len(set(ids))==60
    L=(src/'plan2.h').read_text()
    jobs=[]
    for h,n,p in re.findall(r'\{(\d+)u,(\d+),\{([0-9,]+)\}\}',L):
        key=(int(h),int(n))
        if not jobs or jobs[-1][0]!=key:jobs.append((key,[]))
        jobs[-1][1].append(list(map(int,p.split(','))))
    assert len(jobs)==60 and len(set(x for x,v in jobs))==60
    chosen=Path('cert/library/plan60.g6').read_bytes().splitlines()
    assert len(chosen)==60
    proof=Path('cert/library/all.jsonl').read_text().splitlines()
    known={}
    def do(k):
        num,tag,pf=json.loads(proof[k-1])
        assert num==k and tag!='real'
        if tag=='map' and pf[0] not in known:
            assert 0<pf[0]<k
            do(pf[0])
        verify(orig[k-1],tag,pf,known)
        known[k]=decode(orig[k-1].split('\t')[-1].encode())
    used=Counter();orders=0;classes=Counter()
    for j,(k,((h,n),perms),w) in enumerate(zip(ids,jobs,chosen)):
        name,i,G=orig[k].split('\t')
        assert G.encode()==w
        number,tag,pf=json.loads(proof[k])
        assert number==k+1 and tag!='real'
        do(number)
        G=decode(w)
        v,H=idcode(G)
        assert h==v and n==len(H)
        assert min(map(len,G))>=3 and 10<=n<=15
        assert sum(len(G[i]&G[j]) for i in range(n) for j in G[i])>=18
        for p in perms:
            assert sorted(p)==list(range(n))
            assert all(H[u]&set(p[:t]) for t,u in enumerate(p) if t)
        orders+=len(perms)
        used[tag]+=1;classes[name]+=1
    print('Checked input rows',len(ids),'and',orders,'traversal orders')
    print('Pattern sources',dict(classes),'geometry',dict(used))
    print('Ordered pattern-file digest',hashlib.sha256(Path('cert/library/plan60.g6').read_bytes()).hexdigest())
if __name__=='__main__':catalogue();check()

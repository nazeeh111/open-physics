"""Independent arithmetic check of the filtered order-28 and control censuses."""
from collections import Counter
from pathlib import Path
import re,hashlib,sys
import counts
from check import decode
from itertools import combinations
if not __debug__:raise SystemExit('Assertions required.')
def logs(n,level,parts):
    prefix=Path(f'results/filter{n}_{level}_{parts}')
    assert not any(prefix.glob('*.running')) and not any(prefix.glob('*.ready'))
    expected=hashlib.sha256(Path('scratch/control20' if n==26 else 'scratch/fastpre').read_bytes()).hexdigest()
    assert (prefix/'program.sha256').read_text()==expected+'\n'
    C=counts.census(n,level,parts,folder=prefix)
    for i in range(parts):
        trail=(prefix/f'{i}.log').read_text().splitlines()
        q=re.fullmatch(r'checked (\d+) core (\d+) nontrivial (\d+) pruned (\d+)',trail[-2]);assert q
        scanned,core,calls,excluded=map(int,q.groups())
        assert scanned>=core>=calls>=excluded>0
        visits=int(re.search(r'calls=(\d+)',trail[-1])[1])
        subtrees=sum(v for (r,b),v in C.items() if b==level)
        assert scanned-excluded-visits==subtrees-len(range(i,subtrees,parts))
    return C
def saved(prefix,n):
    return counts.parse(Path(f'results/{prefix}{n}.txt').read_text(),n)
def row(A,n):return sum(v for (m,t),v in A.items() if m==n)
def check_ranks():
    L=Path('cert/library/plan60.g6').read_bytes().splitlines()
    assert len(L)==60
    profile=Counter()
    for ln in L:
        G=decode(ln)
        s={0}
        while True:
            T=s|set.union(*(G[x] for x in s))
            if T==s:break
            s=T
        assert len(s)==len(G)
        assert max(len(a&b) for a,b in combinations(G,2))<=1
        assert min(map(len,G))>=3
        e=sum(map(len,G))//2
        h=sum(len(G[i]&G[j]) for i in s for j in G[i])
        assert h%6==0
        d=e-len(G)+1-h//6
        assert d>=3
        profile[d]+=1
    print('Independent cycles after removing triangle boundaries',dict(sorted(profile.items())))
def main():
    check_ranks()
    a=saved("pre",25)
    for n in range(21,26):
        assert counts.restrict(a,n)==saved("pre",n)
        if n>=23:assert counts.restrict(a,n)==saved("fastpre",n)
    assert a==saved("rank",25)
    B=counts.euler(a,25)
    D=saved('control',25)
    assert row(B,25)==3733419 and row(counts.euler(D,25),25)==4014401
    print("order 25  20 patterns: 4014401, 60 patterns:",row(B,25))
    raw=counts.census(28,12,256)
    # Only a connected 28-ray component or components of order <=25
    # can contribute to a 28-ray structure.
    Q=a.copy()
    Q.update({(v,t):c for (v,t),c in raw.items() if v==28 and t<=14})
    R=counts.euler(Q,28)
    full=counts.euler(raw,28)
    terms=[3,46,1007,27468,643198,10217723,88006493,291556837,235674880,28493858]
    assert not any(R[28,b] for b in range(10))
    for t in range(10,15):
        assert R[28,t]==terms[t-10]
        print('order 28, bases',t,'unfiltered',full[28,t],'filtered',R[28,t])
    if '--control' in sys.argv:
        G=logs(26,10,48)
        assert counts.restrict(G,25)==D
        X=counts.euler(G,26)
        print('order 26, 20 patterns',row(X,26))
        assert row(X,26)==21092893
    if '--all' in sys.argv:
        F=logs(28,12,512)
        assert counts.restrict(F,25)==a
        S=counts.euler(F,28)
        for n in (26,27,28):
            print('order',n,'60 patterns',row(S,n))
        obs=[S[28,t] for t in range(10,19)]+[sum(S[28,t] for t in range(19,29))]
        print('order 28 filtered rows',obs)
        assert all(F[j]<=raw[j] for j in F)
        assert obs==terms and sum(obs)==654621513==row(S,28)
        print('All ten order-28 tallies reproduced.')
if __name__=='__main__':main()

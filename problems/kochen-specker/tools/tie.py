"""Integer controls from the two-pairs note, including the sharp example."""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import sys,subprocess
if not __debug__:raise SystemExit('Enable assertions.')
def analyze(n,dot2):
    raw=Path(f'ref/sources/tie-{n}.txt').read_text().splitlines()
    A,B=[tuple(map(int,l.split()[2:])) for l in raw if l.startswith('# pair ')]
    table=[tuple(map(int,l.split())) for l in raw if l.strip() and not l.startswith('#')]
    assert len(table)==n and all(len(v)==3 for v in table)
    assert len(set(A+B))==4 and set(A+B)<=set(range(n))
    def dot(i,j):return sum(x*y for x,y in zip(table[i],table[j]))
    def c(i,j):return Fraction(dot(i,j)**2,dot(i,i)*dot(j,j))
    assert all(0<=c(*e)<1 for e in combinations(range(n),2))
    assert 0<c(*A)==c(*B)==dot2<1
    assert all(any(dot(i,j)==0 for j in B) for i in A)
    pole,=[v for v in range(n) if all(dot(i,v)==0 for i in A+B)]
    T=[s for s in combinations(range(n),3) if all(not dot(*e) for e in combinations(s,2))]
    assert sum(len(set(s)&set(A+B))==2 and pole in s for s in T)==2
    # Solve by an independent truth assignment recursion on the edge
    # clauses and basis clauses. A variable ranges over {0,1}.
    C=[[-1-i,-1-j] for i,j in combinations(range(n),2) if dot(i,j)==0]+[[i+1 for i in s] for s in T]
    def branch(mark,off):
        while True:
            nextpos=0;size=4
            for clause in C:
                free=[abs(j)-1 for j in clause if not (mark|off)>>(abs(j)-1)&1]
                if any((mark if j>0 else off)>>(abs(j)-1)&1 for j in clause):continue
                if not free:return None
                if len(free)<size:
                    size=len(free);nextpos=1<<free[0];pos=clause[0]>0
            if not nextpos:return mark
            if size>1:
                x=branch(mark|nextpos,off)
                if x is not None:return x
                off|=nextpos
            elif pos:mark|=nextpos
            else:off|=nextpos
    for pair in (A,B):assert branch(sum(1<<i for i in pair),0) is None
    assignments=[]
    for i in (*A,*B,pole):
        M=branch(1<<i,0)
        assert M is not None and M>>i&1
        assert all(sum(M>>v&1 for v in s)==1 for s in T)
        assert all(dot(u,v) for u,v in combinations(range(n),2) if M>>u&M>>v&1)
        assignments.append(M)
    print(n,'rays',len(T),'bases',len(C)-len(T),'pairs','pole',pole,'forbidden',A,B,'squared cosine',dot2,'marking masks',assignments,flush=True)
    return T
if __name__=='__main__':
    for n,num,den in [(17,1,5),(19,1,2),(23,16,25),(24,2,3)]:
        T=analyze(n,Fraction(num,den))
        if n==17 and '--control' in sys.argv:
            data=' '.join(map(str,[n,len(T),*(i+32*j+1024*k for i,j,k in T)]))+'\n'
            pos=subprocess.run(['scratch/tied','scratch/tiecontrol.gz'],input=data,text=True,capture_output=True,check=True)
            assert pos.stdout and all(line.startswith('C 17 ') for line in pos.stdout.splitlines())
            print('Positive control retained',len(pos.stdout.splitlines()),'candidate graphs on 17 rays')

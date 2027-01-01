"""Lists the numeric parameters, with no choice of azimuthal slot for the added pairs."""
from project5 import cost
from seam import triples,phase
import sys
n=int(sys.argv[1])
for k in range(6):
    a=phase(k);Q=list(triples(k))
    for dup in range(1+int(k==5)):
        plans=list(cost(k,dup,n,True))
        print(k,dup,len(Q),len(plans))
        for S in Q:print(*a,*(j for q in S for j in q))
        for E,F,p,m in plans:
            print(m,len(p),*p,end=' ')
            for x in (E,F):print(x[4],len(x[3]),*(i for pair in x[3] for i in pair),end=' ')
            print()

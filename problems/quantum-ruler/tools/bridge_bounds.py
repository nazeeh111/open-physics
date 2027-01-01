"""Check every operator comparison used for the dimer array.

Only the *proposal* of a positive vector uses numerical linear algebra.
The final tests on 6- and 10-spin stars are strict integer inequalities.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import lcm

from quantum_ruler import bridges as br


def check(ok, what):
    if not ok:
        raise ArithmeticError(what)


@lru_cache(None)
def sector(n):
    if n%2:
        raise ValueError("zero magnetization needs even n")
    return {x:i for i,x in enumerate(x for x in range(1<<n) if x.bit_count()==n//2)}


def hamiltonian(n,bonds,offset):
    """Spin dots in total S_z=0. One real sparse row per basis vector."""
    states=sector(n)
    scale=lcm(4*offset.denominator,*(4*w.denominator for _,_,w in bonds))
    rows=[]
    for state,i in states.items():
        row={i:int(scale*offset)}
        for a,b,w in bonds:
            check(0<=a<n and 0<=b<n and a!=b,"unphysical link")
            flip=(1<<a)|(1<<b)
            unit=int(w*scale/4)
            if (state&flip) in (0,flip):
                row[i]+=unit
            else:
                row[i]-=unit
                z=states[state^flip]
                row[z]=row.get(z,0)+2*unit
        rows.append(row)
    check(all(x==rows[j][i] for i,row in enumerate(rows) for j,x in row.items()),
          "asymmetric spin Hamiltonian")
    return rows


def semidefinite(a):
    """Exact Schur complements, with a separate test for null diagonals."""
    a=[list(map(Q,row)) for row in a]
    for i,row in enumerate(a):
        if row[i]<0:
            return False
        if not row[i]:
            if any(row[i+1:]):
                return False
            continue
        for j in range(i+1,len(a)):
            for k in range(j,len(a)):
                a[j][k]-=row[j]*row[k]/row[i]
    return True


def pair_matrices():
    # Strong dimers 01 23 45. Translate the same oriented weak pair by one.
    for n,bonds,offset in [
        (6,[(0,1,Q(1,6)),(2,3,Q(7,6)),(4,5,Q(1,6)),
            (1,2,Q(1,2)),(3,4,Q(1,2))],Q(9,8)+Q(1,10)),
        (4,[(0,1,Q(9,8)),(0,2,Q(1,2)),(0,3,Q(1,2))],Q(27,32)+Q(1,8))]:
        rows=hamiltonian(n,bonds,offset)
        yield [[row.get(i,0) for i in range(len(rows))] for row in rows]


def local():
    for a in pair_matrices():
        check(semidefinite(a),"translated marginal bound")
    t=br.COEFF
    # Splitting the central bond, or grouping BC together and AD together.
    check(t>=Q(1,2) and (3*t-Q(1,2))**2>=1+t*t,"product cut")
    # Conditional operator after fixing the isolated outer spin up.
    for a,b,c in [(2*t,t,t),(3*t/2,3*t/2,3*t/2)]:
        block=[[a-Q(1,4),Q(1,2),0],[Q(1,2),b-Q(1,4),t/2],[0,t/2,c+Q(1,4)]]
        check(semidefinite(block),"one-spin product cut")
    # In the singlet block, after shifting by the rounded quantum gain.
    u=br.singlet_gain(t)
    check(u>=0 and u*(2*t-Q(1,2)+u)>=Q(3,16) and u+t>=Q(3,4),"quantum gain")


def star(spec,signs):
    t=br.NEIGHBOR
    coeff=spec["edges"]*2
    size=len(coeff)
    c=spec['center']-sum(coeff)*t
    check(len(signs)==size and all(z in (-1,1) for z in signs),"incomplete signs")
    check(0<t and 0<c and spec["debit"]>0 and min(coeff)>0,"bad star weights")
    bonds=[(0,1,c)]
    for i,k in enumerate(coeff):
        bonds.append((2+2*i,3+2*i,t*k))
        bonds.append((int(i>=size//2),2+2*i,k*signs[i]/2))
    # The T-operator coefficients sum to the prescribed center budget.
    return hamiltonian(2+2*size,bonds,spec["debit"]+3*spec["center"]/4)


def propose(rows):
    import numpy as np
    n=len(rows)
    a=np.zeros((n,n))
    for i,row in enumerate(rows):
        for j,x in row.items():
            a[i,j]=x if i==j else -abs(x)
    x=np.linalg.solve(a,np.ones(n))
    return [round(float(t)) for t in x*(2**60/np.max(x))]


def dominates(rows,vector):
    """Diag(v)^-1 H diag(v) has Gershgorin disks strictly right of zero."""
    return (len(rows)==len(vector) and all(type(x) is int and x>0 for x in vector)
            and all(row[i]*vector[i]>sum(abs(w)*vector[j] for j,w in row.items() if i!=j)
                    for i,row in enumerate(rows)))


def verify():
    local()
    count=0
    for name,s in br.TABLE["scenarios"].items():
        check(br.trial(s)>0,"variational comparison")
        for spec in br.stars(s):
            for signs in product((-1,1),repeat=2*len(spec["edges"])):
                rows=star(spec,signs)
                check(dominates(rows,propose(rows)),f"failed {name} {spec} {signs}")
                count+=1
        print(f"Verified {name} stars",flush=True)
    print(f"PASS four-spin cuts, pair bounds and {count} signed stars",flush=True)


if __name__=="__main__":
    verify()

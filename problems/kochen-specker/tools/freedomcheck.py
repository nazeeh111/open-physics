"""Second computation for FREEDOM.md. Enumerate integer partitions,
allow looser block ceilings and evaluate angles using inverse cosines.
"""
from fractions import Fraction as R
from itertools import product
from fancheck import aggregate, both, Box

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

# Proved in the note by looking at a vertex of maximum degree.
f=[0,0,1,3,4,6,7,9,11,13,16,18,21,24,27,30]


def costs():
    A=R(156,10000)
    F=both(R(1,2))[0]
    U=2*F-Box(R(1,3),R(1,3))
    U.below(A)
    H,d=aggregate(R(14,5))
    d.below(A)
    (H-R(4,5)*d).below(R(92,10000))
    aggregate(4)[0].below(2*A)
    for q in (1,2,3):
        for z in range(q+1):
            single=z*U+(q-z)*aggregate(3)[0]
            combined=2*aggregate(2+R(q,2))[0]
            assert min(single.b,combined.b)<A*q+(4-z)*R(4,1000)


def integer_partitions(n,k,at_least=3):
    if k==1:
        if n>=at_least:
            yield (n,)
        return
    for d in range(at_least,n//k+1):
        for p in integer_partitions(n-d,k-1,d):
            yield (d,)+p


def lower(n,t):
    w=3*t-n
    M=max(3*t,n+(3*t+1)//2)
    if w<=12:
        while 312*(M-3*t+f[w])+80*(2*w-f[w])<10000:
            M+=1
    return M


def full(d):
    # A direct ceiling from counting neighbours of the interior set.
    # c vertices outside the boundary, u edges among them.
    best=2*d-2
    for c in range(2,d):
        g=d-c
        for u in range(f[c]+1):
            a,b=divmod(2*u,c)
            two=(c*a*(a-1))//2+b*a
            cut=g+c*(c-1)//2-two
            best=max(best,g+min(f[d],g//2+u+cut))
    return best


def main():
    costs()
    for i in range(1,12):
        assert 312*(f[i+1]-f[i])-80*(f[i+1]-f[i]-1)-276>0
    print("Full block ceilings for sizes 3 to 15",*[full(d) for d in range(3,16)])
    limits={12:100,11:13,10:12,9:11}
    for budget,end in limits.items():
        left=set()
        ceiling={}
        for n in range(3,31):
            for k in range((budget+1)//2,(n-3)//3+1):
                for ds in integer_partitions(n-3,k):
                    for costs_tuple in product((1,2),repeat=k):
                        if sum(costs_tuple)<budget:
                            continue
                        M=3+sum(full(d) if p==2 else d+f[d] for d,p in zip(ds,costs_tuple))
                        ceiling[n]=max(ceiling.get(n,0),M)
                        for t in range(11,min(end,M//3)+1):
                            if M>=lower(n,t):
                                left.add((n,t,tuple(zip(ds,costs_tuple))))
        print('At least',budget,'parameters, edge ceilings',list(ceiling.values()))
        if budget==9:
            assert left=={
                (30,11,((3,2),)*4+((15,1),)),
                (30,11,((3,2),)*3+((4,2),(14,1)))}
        else:
            assert not left,left
    print('Only the two partitions discussed in Section 5 remain.')


if __name__=='__main__':
    main()

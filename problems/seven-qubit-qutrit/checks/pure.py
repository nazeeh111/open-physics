"""Three extra probes in the pure case and exact checks of the identities."""
from fractions import Fraction as F
from math import comb
from three import basis, check, form, indices, label, objectives, P, reduce as eliminate, unit
from pair import group

# Three positive terms, the last one using the complement of the
# single-error projector in the third tensor position.
tests=[
    ('b',6,0,[86364, -15465, -100000, 30931, -59091, -15465, 72727],
     F('195770554126852132183/3145346247778540096663323673881365643264')),
    ('b',7,1,[-50000, 24998, 100000, -49999, -50001, 25002],
     F('664290892625558515009/25162769982228320773306589391050925146112')),
    ('D0b',7,0,[64659, 22897, -100000, 36568, -21054, -78644, -15813, 91388],
     F('63767175132986689/465977221893117051357529433167609724928')),
]


def complement_form(r,k,z):
    check(0<=2*k<=r<=7 and len(z)==r-2*k+1,'complement test size')
    v=[0]*len(indices)
    for (i,j),row in group(P,True,7,r,k).items():
        for w,h in row.items():
            t=label(w)
            if t is not None:
                a=sum(d in (2,3,4) for d in w)
                coeff=128*int(a==0)-3*(22-4*a)
                v[indices.index(t)]+=z[i]*z[j]*h*coeff*6**7
    return v


def pure_basis():
    p=basis()
    for j,(a,b,c,d) in enumerate(indices):
        if not {1,2}.isdisjoint({a+b+d,a+c+d,b+c+d}):
            v=eliminate([int(i==j) for i in range(len(indices))],p)
            if any(v):
                k=max(i for i,z in enumerate(v) if z)
                check(k!=unit,'unphysical normalization')
                p[k]=v
    check(len(p)==51,'pure dimension')
    return p


def replay():
    pivots=pure_basis()

    def constant(v):
        for i,row in sorted(pivots.items(),reverse=True):
            k=F(v[i],row[i])
            v=[a-k*b for a,b in zip(v,row)]
        check(not any(x for i,x in enumerate(v) if i!=unit),'nonconstant form')
        return v[unit]

    def wt(j):
        return [int(u==(0,0,j,0))*3**j*comb(7,j) for u in indices]

    check(constant(objectives()['s'])==0,'spin overlap')
    for j,a,b in [(4,F(17,3),-2),(5,18,0),(6,F(44,3),2),(7,F(10,3),-1)]:
        check(constant([h-b*z for h,z in zip(wt(j),wt(3))])==a,'A'+str(j))
    v=[-z for z in wt(3)]
    for kind,r,k,y,c in tests:
        check(c>0,'negative multiplier')
        check(kind in ('b','D0b'),'invalid witness kind')
        t=form('b',r,k,y) if kind=='b' else complement_form(r,k,y)
        v=[a+c*b for a,b in zip(v,t)]
    val=-constant(v)
    check(val==F('29530842379183745695691670746801/592520678066402500607210074319979')>F(49839,10**6),'bound')
    print('Pure shadow overlap = 0, weights 4-7 verified, A3 >=',val)


def action():
    # The claimed vector solution is checked on the three independent
    # right-hand sides tr(Z) V, V Z, R3(Z) V. The unknown columns 4-7
    # have a nonsingular integer coefficient matrix.
    rows=[(1,0,0),(0,0,0),(0,0,0),(0,0,1),
          (-9,44,-2),(6,36,0),(8,20,2),(-6,28,-1)]
    T=[[1,21-4*j,9*comb(7-j,2)-3*j*(7-j)+comb(j,2),
        (-1)**j,(-1)**j*(22-4*j),
        (-1)**j*(9*comb(7-j,2)-3*j*(7-j)+comb(j,2))] for j in range(8)]
    def det(M):
        if not M:
            return 1
        return sum((-1)**j*x*det([r[:j]+r[j+1:] for r in M[1:]])
                   for j,x in enumerate(M[0]))
    check(det([r[:4] for r in T[4:]])!=0,'singular transform')
    prod=[[sum(a*b for a,b in zip(w,v)) for v in zip(*rows)] for w in zip(*T)]
    check(prod==[[0,128,0],[0,0,0],[0,0,0],[0,0,0],[-96,320,-32],[384,-384,0]],'actions')
    print('Six weight-component action identities verified.')


if __name__=='__main__':
    replay()
    action()

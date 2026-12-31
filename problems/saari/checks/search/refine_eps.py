import sys,time
from decimal import Decimal as Z,getcontext
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'jets'))
from check import *
getcontext().prec=96
def epsilon_initial(t):
    z=t[0]*0
    a,b,e,c,d,f,r,x=[Dual(v,[z]) for v in t]
    zero=a*0
    one=zero+1
    eps=Dual(z,[z+1])
    y=one/2+eps*x
    return [one,one,eps,eps*r],[(zero,zero,one),(zero,zero,-one),(a,b,zero),(c,d,zero)],[(y,zero,zero),(-y,zero,zero),(zero,zero,e),(zero,zero,f)]
def epsilon_equations(t,k=14):
    m,Q,V=epsilon_initial(t)
    _,u=expand(m,Q,V,k)
    return [x.grad[0] for x in [centered_square(m,V)-u[0],*u[2::2]]]
def solve(a):
    for j in range(6):
        f=epsilon_equations(variables(a))
        A=[x.grad + [-x.value] for x in f]
        for h in range(8):
            p=max(range(h,8),key=lambda i:abs(A[i][h]))
            A[h],A[p]=A[p],A[h]
            A[h]=[v/A[h][h] for v in A[h]]
            for i in range(8):
                if i!=h:A[i]=[x-y*A[i][h] for x,y in zip(A[i],A[h])]
        a=[x+y[-1] for x,y in zip(a,A)]
        print(j,max(abs(u[-1]) for u in A),file=sys.stderr,flush=True)
        if max(abs(u[-1]) for u in A)<Z('1e-81'):break
    for x in a:print(x)
    print('coeff',epsilon_equations(a,16)[-1]/153,file=sys.stderr)
if __name__=='__main__':
    text=open('epsilon7.txt').readlines()[int(sys.argv[1])]
    vals=list(map(Z,text.split()[4:]))
    vals.append(-epsilon_equations(vals+[Z(0)],0)[0]/2)
    solve(vals)

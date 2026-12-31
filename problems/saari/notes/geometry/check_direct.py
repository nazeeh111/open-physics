"""Replay the equal-cycle series at selected finite-field data.

This is a diagnostic check of the symbolic recursion, not the elimination.
It uses unshifted component vectors and direct dot products and constructs
the full linear system via nine trial perturbations at each step.
"""
from exp import run

p=101
i=10
r=26
half=pow(2,-1,p)
shifts=[-2,2,2,-1,1,1,0,0,0]

def add(*series):
    out={}
    for s in series:
        for k,x in s.items():
            out[k]=(out.get(k,0)+x)%p
    return {k:x for k,x in out.items() if x}

def scale(a,s,d=0):
    return {k+d:(x*a)%p for k,x in s.items() if x*a%p}

def mul(s,t):
    return add(*(scale(x,t,k) for k,x in s.items()))

def dot(a,b):
    return add(*(mul(a[j],b[k]) for j,k in ((0,1),(1,0),(2,2))))

def cubic_inverse_root(series,n):
    """Find y by y^2 series^3=1, constant term +1."""
    assert series.get(0)==1 and min(series)==0
    c=mul(mul(series,series),series)
    out={0:1}
    for k in range(1,n+1):
        prev=sum(x*y*c.get(k-l-m,0) for l,x in out.items() for m,y in out.items())
        out[k]=(-half*prev)%p
    return out

def evaluate(n,s,flags):
    u,v,w=s[:3],s[3:6],s[6:]
    squares=[dot(q,q) for q in [u,v,w]]
    inertia=add(squares[0],squares[1],scale(2,squares[2]))
    residual=[((n+d)**2)*q.get(n+d,0) for d,q in zip(shifts,s)]
    for start,square,scalar,lim in [(0,squares[0],4,1),(3,squares[1],1,2*r)]:
        inv=cubic_inverse_root(scale(pow(lim,-1,p),square),n)
        for l in range(start,start+3):
            residual[l]-=scalar*mul(s[l],inv).get(n+shifts[l],0)
    for (e,d),c in zip([(1,1),(1,-1),(-1,1),(-1,-1)],[1,flags[0],i,i*flags[1]]):
        pos=[add(w[k],scale(e*half,u[k]),scale(d*half,v[k])) for k in range(3)]
        inv=scale(c**3,cubic_inverse_root(scale(e,dot(pos,pos),2),n),3)
        force=[mul(x,inv) for x in pos]
        for l in range(9):
            residual[l]-=2*[e,d,1][l//3]*force[l%3].get(n+shifts[l],0)
    return [x%p for x in residual],inertia.get(n,0)

def solve(matrix,output):
    M=[a+[b] for a,b in zip(matrix,output)]
    for j in range(len(M)):
        k=next(i for i in range(j,len(M)) if M[i][j]%p)
        M[j],M[k]=M[k],M[j]
        M[j]=[x*pow(M[j][j],-1,p)%p for x in M[j]]
        for i in range(len(M)):
            if i!=j:
                M[i]=[(x-y*M[i][j])%p for x,y in zip(M[i],M[j])]
    return [row[-1] for row in M]

def value(expr,point):
    return sum(c.numerator*pow(c.denominator,-1,p)*
               product_mod(point,m) for m,c in expr.d.items())%p

def product_mod(data,exps):
    out=1
    for a,b in zip(data,exps):
        out=out*pow(a,b,p)%p
    return out

def replay(flags,N,target,a,E,h,k):
    point=i,r,a,E,h,k
    lead=[1,half,h,a,r*pow(a,-1,p)%p,k,E,1,0]
    data=[{e:x} for e,x in zip(shifts,lead)]
    for n in range(1,N+1):
        def trial(vals):
            for q,d,x in zip(data,shifts,vals):
                q[n+d]=x
            vector,trace=evaluate(n,data,flags)
            if n==1: vector[4]=trace
            if n==2: vector[1]=trace
            return vector
        const=trial([0]*9)
        pert=[trial([int(k==j) for k in range(9)]) for j in range(9)]
        M=[[(x-y)%p for x in row] for row,y in zip(zip(*pert),const)]
        sol=solve(M,[-x for x in const])
        assert trial(sol)==[0]*9
        raw,trace=evaluate(n,data,flags)
        assert trace==value(target[n,'trace'],point)
        if n<=2:
            reg=(-n*n*half*raw[4 if n==1 else 1])%p
            assert reg==value(target[n,'reg'],point)
    return True

if __name__=='__main__':
    for flags in [(1,1),(1,-1),(-1,-1)]:
        N=10 if flags==(-1,-1) else 4
        target=run(flags,N)
        for point in [(23,17,0,4),(33,0,5,7),(2,3,17,11)]:
            assert replay(flags,N,target,*point)
        print('Direct 9-component comparison passed for',flags,'through',N,flush=True)

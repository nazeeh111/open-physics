from bound_eps import *
def model(t, h, lam, eps, degree=12):
    delta=t[7]
    x=t.copy()
    x[7]=t[0]*0+h
    return eq(x,delta,eps,lam,degree)
def solve(seed, height, maxit=18):
    x=list(map(Z,seed.split()))
    lam=x.pop(6)
    x+=[Z(0)]*7
    for n in range(maxit):
        t=time.time()
        f=model(variables(x),height,lam,Z(0))
        A=[r.grad+[-r.value] for r in f]
        for j in range(len(A)):
            p=max(range(j,len(A)),key=lambda i:abs(A[i][j]))
            A[j],A[p]=A[p],A[j]
            A[j]=[u/A[j][j] for u in A[j]]
            for i in range(len(A)):
                if i!=j:A[i]=[u-A[i][j]*v for u,v in zip(A[i],A[j])]
        x=[a+b[-1] for a,b in zip(x,A)]
        err=max(abs(a[-1]) for a in A)
        print('time',time.time()-t,'it',n,'err',float(err),'delta',x[7],flush=True,file=sys.stderr)
        if err>Z('0.5'):break
        if err<Z('1e-72'):
            print('odd and even',model(x,height,lam,Z(0),14)[-2:],file=sys.stderr)
            for a in x:print(a)
            print(height)
            print(lam)
            break
if __name__=='__main__':
    solve(open('eps0.txt').read(),Z(sys.argv[1]))

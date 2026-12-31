"""The missing homogeneous degrees of freedom of a periodic planar partition.
The independent lattice strain E and reciprocal metric I+L are both symmetric and traceless in first order.
"""
from certificate import *
BASIS=(((1,0,0),(0,0,0),(0,0,-1)),((0,0,0),(0,1,0),(0,0,-1)),
       ((0,1,0),(1,0,0),(0,0,0)),((0,0,1),(0,0,0),(1,0,0)),((0,0,0),(0,0,1),(0,1,0)))
def mv(A,v):return tuple(dot(r,v) for r in A)
def pull(g,B):
    p,s,_=g
    return tuple(tuple(s[p.index(i)]*s[p.index(j)]*B[p.index(i)][p.index(j)] for j in range(3)) for i in range(3))
def project(i,g):
    # 7*4 periodic variables (origin pinned), L slots 28:33, E slots 33:38.
    p,s,a=g
    T=[{} for _ in variables(i)]
    for k,(j,N) in enumerate(sites(i)):
        offset=4*(a[j]-1)
        if offset>=0:
            for d in range(3):T[4*k+d][offset+p.index(d)]=s[p.index(d)]
            T[4*k+3][offset+3]=1
        for l,B in enumerate(BASIS):
            r=mv(pull(g,B),N)
            for d in range(3):
                if r[d]:T[4*k+d][28+l]=F(r[d],2)
            # Z=5b/2 and b=N.LN/8
            w=F(5*dot(N,r),16)
            if w:T[4*k+3][28+l]=w
    return T
def face_jets(i):
    data=[]
    for t in range(4):
        values=[]; sample(i,t,values);data.append(values)
    for j,Y in enumerate(zip(*data),1):
        vals,G=zip(*Y)
        yield j,sites(i)[j][1],interp(vals),gather(G)
def strain_matrix():
    N=38
    H,P,_=augmented()
    A=[[ [0]*9 for b in range(N)] for a in range(N)]
    for i in REP:
        Y=list(face_jets(i))
        for a in range(2) if i==0 else range(2,8):
            g=next(u for u in GROUP if u[2][i]==a)
            T=project(i,g)
            for (l,r),V in H[i].items():
                for x,w in T[l].items():
                    for y,z in T[r].items():
                        axpy(w*z,V,A[x][y])
                        if l!=r:axpy(w*z,V,A[y][x])
            for j,M,z,G in Y:
                m=dot(M,M)
                def emit(x,y,c,u):
                    if not c:return
                    off=(m-4)*3
                    for t,v in enumerate(u):A[x][y][off+t]+=c*v*(2 if m==4 else 1)
                def couple(x,l,c,u):
                    for y,b in T[l].items():
                        emit(x,y,b*c,u);emit(y,x,b*c,u)
                e=[mv(pull(g,C),M) for C in BASIS]
                h=[F(dot(M,v),m) for v in e]
                for k in range(5):
                    for l,v in G.items():
                        couple(33+k,l,-h[k]*(F(2,5) if l%4==3 else 1),v)
                    for d in range(3):
                        c=-4*(e[k][d]-h[k]*M[d])/m
                        couple(33+k,4*j+d,c,z);couple(33+k,d,-c,z)
                    for l in range(5):emit(33+k,33+l,F(2*dot(e[k],e[l]),m)-h[k]*h[l],z)
    assert all(A[a][b]==A[b][a] for a,b in product(range(N),repeat=2))
    assert all(type(x) in (int,F) for row in A for entry in row for x in entry)
    return A
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    A=strain_matrix()
    print('homogeneous Hessian dimension',len(A),flush=True)
    print('strict margin 1/100000, final determinant bits',positive((A[a][b] for a,b in combinations_with_diag(range(len(A)))),len(A),F(1,100000)))

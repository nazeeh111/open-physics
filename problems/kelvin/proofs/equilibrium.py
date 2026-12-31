"""Assemble the symmetry-fixed equations. Newton is used only in the untrusted producer."""
from moments import *
def footprint(model,z):
    return sum(n*volume(model.positions(t,z)) for t,n in zip(model.reps,model.mult) if t[0] in O[:2])
def symmetric(model,Z,p):
    G=[0]*13;B=[0]*13; H=[[0]*13 for _ in range(13)]
    area=V=0
    for (A,v,g,w,h,k,n),tag,m,T in zip(Z,model.reps,model.mult,model.I):
        active=int(tag[0] in O[:2])
        area+=m*A; V+=m*active*v
        for a,I in enumerate(T):
            for i,r in I.items():
                G[i]+=m*g[a]*r
                B[i]+=m*active*w[a]*r
                for b,J in enumerate(T):
                    y=m*r*(h[a][b]-p*active*k[a][b])
                    for j,s in J.items():H[i][j]+=y*s
    r=[a-p*b for a,b in zip(G,B)]
    assert all(type(t) in (int,F) for row in [[area,V],r,B,*H] for t in row)
    return area,V,r,B,H
def equivariant_map(model):
    R=[]
    for k,l in model.labels:
        u=model.nodes[k][0][l];d=dot(u,u)
        R.append([F(dot(u,T.get(k,ZERO)),d) for T in model.invariants])
    return R
def exact_volume(m,z):
    v=footprint(m,z)
    centers={c for k,c in m.centers.items() if k[0] in O[:2] or tuple((x+y)%4 for x,y in zip(*k)) in O[:2]}
    L=[i for i,k in enumerate(m.invariants) if set(k)==centers]
    assert len(L)==1
    j=L[0]
    w=z.copy();w[j]+=1
    g=footprint(m,w)-v
    z[j]+=(2-v)/g
    assert footprint(m,z)==2
    return z
def solve(A,b):
    # Exact Gaussian elimination on rounded entries.
    D=10**40
    M=[[F(round(x*D),D) for x in row+[y]] for row,y in zip(A,b)]
    for k in range(len(M)):
        v=M[k][k]
        M[k]=[x/v for x in M[k]]
        for j in range(len(M)):
            if k!=j:
                z=M[j][k]
                M[j]=[a-z*x for a,x in zip(M[j],M[k])]
    return [r[-1] for r in M]
def make():
    m=Model()
    z=[F(str(k)) for k in json.loads(Path('.scratch/qstart.json').read_text())]
    p=z.pop()
    for j in range(3):
        Z=data(m,z,True)
        A,V,r,B,H=symmetric(m,Z,p)
        print('S',float(A/4),'V err',float(V-2),'resid',max(map(lambda a:float(abs(a)),r)),flush=True)
        if j>0 and max(map(abs,r))<F(1,10**27):
            from quadratic import verify_symmetric, verify_cells
            verify_symmetric(m,z,p,Z)
            verify_cells(m,Z,p)
            return
        step=solve([row+[b] for row,b in zip(H,B)]+[B+[0]],r+[V-2])
        D=10**35
        z=exact_volume(m,[F(round((x-h)*D),D) for x,h in zip(z,step)])
        p=F(round((p+step[-1])*D),D)
        assert abs(p-F(166,1000))<F(1,1000)
        (ROOT/'proofs'/'stationary.json').write_text(json.dumps([str(x) for x in z+[p]])+'\n')
    raise RuntimeError('Residual did not converge')
if __name__=='__main__':make()

"""Direct 2x2 matrix evaluation for the singular case and both limits.
Finite samples test the signs and powers. The limiting proof uses expansion.
"""
from decimal import Decimal as D,getcontext
if not __debug__:
    raise RuntimeError("Run without -O so all algebraic checks are active.")
getcontext().prec=235
z,o,t=D(0),D(1),D(2)
r2,r5=t.sqrt(),D(5).sqrt()
def close(u,v,eps='1e-185'):
    assert abs(u-v)<D(eps),(u,v)
def h(x):
    return -x*x.ln() if x>0 else z
def H(xs):
    xs=list(xs)
    assert all(x>=D('-1e-210') for x in xs)
    return sum(h(x) for x in xs)
def trace(A):return A[0]+A[2]
def diagonal(A):return A[0],A[2]
def det(A):return A[0]*A[2]-A[1]*A[1]
def plus(A,B):
    return tuple(x+y for x,y in zip(A,B))
def square(M):
    a,b,c=M
    return a*a+b*b,b*(a+c),b*b+c*c
def root(M):
    u=det(M).sqrt()
    tr=(trace(M)+2*u).sqrt()
    return (M[0]+u)/tr,M[1]/tr,(M[2]+u)/tr
def eigen(M):
    a,b,c=M
    q=((a-c)**2+4*b*b).sqrt()
    return (a+c-q)/2,(a+c+q)/2
def pair(U,T):
    M,N=square(U),square(T)
    a,b=[(x/y).sqrt() if y else z for x,y in zip(diagonal(M),diagonal(N))]
    mean=(a*b*(a.ln()-b.ln())/(a-b) if a*b else z) if a!=b else a
    return 2*(trace(M)-a*U[0]*T[0]-b*U[2]*T[2]-2*mean*U[1]*T[1])
def loss(A,B):
    # I(Z:B)-I(Z:Q), using the measurement table and spectral entropies.
    total=plus(A,B)
    cq=H(eigen(total))-H(eigen(A))-H(eigen(B))
    cc=H(diagonal(total))-H(diagonal(A))-H(diagonal(B))
    return cq-cc
def checked(U,V):
    A,B=square(U),square(V)
    T=root(plus(A,B))
    for x,y in zip(square(T),plus(A,B)):close(x,y)
    local=[(A[i],U[i]*V[i]+U[1]*V[1],B[i]) for i in (0,2)]
    cost=sum(eigen(H)[0] for H in local)
    Bu,Bv=pair(U,T),pair(V,T)
    ell=loss(A,B)
    assert cost>0 and ell>=Bu+Bv>=(2-r2)*cost
    return cost,Bu,Bv,ell
# State (|0,0> + |1> (|0>+i|1>)/sqrt(2))/sqrt(2). Use basis
# |0>,i|1> in the occupied subspace for the amplitudes, preserving Q.
D0=(o/r2,z,z)
E0=(o/(2*r2),)*3
cost,Bu,Bv,ell=checked(D0,E0)
close(cost,(3-r5)/8)
G=(o/2,o/4,o/2)
gamma=eigen(G)[0]
close(gamma,o/4)
# Q2 is empty, both local amplitudes vanish on it. For R use original Fourier phases.
scalars=[z,D(3).sqrt()/2,-D(3).sqrt()/2]
def mi(rows):
    return H(map(sum,rows))+H(map(sum,zip(*rows)))-H(x for row in rows for x in row)
ZR=[[o/6,(1+y)/6] for y in scalars]
XR=[[(2+y+sn*r2*(1+y))/12 for sn in [1,-1]] for y in scalars]
ZQ=[[o/2,o/4],[z,o/4],[z,z]]
HA=H([(1+sn/r2)/2 for sn in [1,-1]])
IZR,IXR,IZQ=map(mi,[ZR,XR,ZQ])
close(HA-IZQ,ell)
hhat=z
for y in scalars:
    U=(o/6,(1+y)/12,(1+y)/6)
    b=G[0]*U[2]+G[2]*U[0]-2*G[1]*U[1]
    if y==0:
        # U=G/3 exactly, a repeated root.
        assert all(abs(3*x-v)<D('1e-225') for x,v in zip(U,G))
        hhat+=o/3
    else:
        hhat+=(b-(b*b-4*det(G)*det(U)).sqrt())/(2*det(G))
gap=2*HA-IXR-IZQ
for a,b in [(1,1),(5,2),(2,5)]:
    L=(D(a*a+b*b)+D(2*a*b)/3).sqrt()
    rhs=HA-IXR-IZR+(2-r2)*gamma*max(z,(a+b-L-b*hhat)/a)
    assert gap>=rhs
    print('Singular pure-state test',a,b,'gap/RHS (nats)',format(gap,'.13f'),format(rhs,'.13f'))
print('cost, pair, loss',*(format(x,'.13f') for x in [cost,Bu+Bv,ell]))
for k in [o/r2,(r5-1)/4]:
    den=1+2*k+2*k*k
    if k==o/r2:close((1+2*k*k)/den,2-r2)
    else:close((1+4*k*k)/den,3-r5)
    for n in [2,4,8,12,18]:
        e=D(10)**(-n)
        U=(e**3,-k*e**4,e**3)
        V=(o,e**2,e)
        assert det(U)>0 and det(V)>0
        cost,Bu,Bv,ell=checked(U,V)
        for a,b in zip([cost,Bu,Bv,ell],[den,1+2*k*k,0,1+4*k*k]):
            assert abs(a/e**8-b)<D(30)*n*e
        print('k',format(k,'.7f'),'eps=10^-'+str(n),'pair/cost',format((Bu+Bv)/cost,'.16f'),'loss/cost',format(ell/cost,'.16f'))
        if n==18:
            if k==o/r2:close((Bu+Bv)/cost,2-r2,'1e-15')
            else:close(ell/cost,3-r5,'1e-15')

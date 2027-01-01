"""Independent numerical checks of the complex conventions and finite marks.
Run python3.13 -B numerical.py with NumPy. These checks exercise examples.
The all-power claims are proved separately in main.tex.
"""
import itertools
import numpy as np

t=10127/15000
a,b=(1+t)/2,(1-t)/2
paulis=np.array([np.eye(2),[[0,1],[1,0]],[[0,-1j],[1j,0]],np.diag([1,-1])])
q=4873/20000
V=(np.sqrt([1-q,q/3,q/3,q/3])[:,None,None]*paulis).transpose(1,0,2).reshape(8,2)
I=np.eye(2)
rng=np.random.default_rng(706747)
def adj(M):
    return M.conj().T
def rand(shape):
    M=rng.normal(size=shape)+1j*rng.normal(size=shape)
    return M/np.linalg.norm(M)
def output(A):
    n,d=A.shape
    return (V@A).reshape(2,4,d).transpose(0,2,1).reshape(2*d,4)
def partial(R,d):
    return np.einsum("iaja->ij",R.reshape(2,d,2,d))
def check(x,y):
    np.testing.assert_allclose(x,y,rtol=2.e-11,atol=2.e-12)
def power(M,p):
    d,U=np.linalg.eigh(M)
    assert min(d)>0
    return (U*d**p)@adj(U)
def gauss():
    d0,d1=2,3
    s0=rand((2,d0))
    s1=rand((2,d1))
    Y=rand((2*d0,2*d1))
    v0,v1=output(s0),output(s1)
    R1=v1@adj(v1)
    B=partial(R1,d1)
    D=np.kron(B,np.eye(d1))
    w=np.trace(np.kron(B,np.eye(d0))@Y@adj(Y))
    rhs=np.trace((R1+D)@adj(Y)@Y)
    amp=np.trace(adj(v0)@Y@v1)
    # A finite quadrature with the independent complex Gaussian pairings
    # through bidegree (2,2). Each nonzero root has weight 1/8.
    grid=[(0,0.5)]+[(np.sqrt(2)*z,0.125) for z in [1,1j,-1,-1j]]
    av=np.zeros(3,complex)
    for case in itertools.product(grid,repeat=d1):
        z=np.array([x for x,p in case])
        prob=np.prod([p for x,p in case])
        u=V@s1@z.conjugate()
        mat=Y@np.kron(I,z[:,None])
        B1=u.reshape(2,4)@adj(u.reshape(2,4))
        av+=prob*np.array([np.trace(adj(v0)@mat@u.reshape(2,4)),
                           np.trace(B1@adj(mat)@mat),
                           np.trace(np.kron(B1,np.eye(d0))@mat@adj(mat))])
    check(av[0],amp)
    check(av[1],rhs)
    assert 0<=av[2].real<=2*w.real
    print("Complex reference contraction passed. Reverse cost / w =",round((av[2]/w).real,8))
def marks():
    # m-group source with an unmarked target. Verify the O(1/m) terms too.
    u,v,X=rand((2,1)),rand((2,1)),rand((2,2))
    A=(V@u).reshape(2,4)
    C=(V@v).reshape(2,4)
    U,J=A@adj(A),C@adj(C)
    x=np.trace(adj(C)@X@A)
    P,W=np.trace(U@adj(X)@X),np.trace(U@X@adj(X))
    P1,W1=np.trace(J@adj(X)@X),np.trace(J@X@adj(X))
    G=abs(x)**2
    def kron_list(arr):
        value=arr[0]
        for z in arr[1:]:
            value=np.kron(value,z)
        return value
    for m in [1,2,3,4]:
        Xs=[kron_list([X if i==j else I for i in range(m)]) for j in range(m)]
        vs=[kron_list([C if i==j else A for i in range(m)]) for j in range(m)]
        target=kron_list([A]*m)
        Y=np.hstack([adj(L) for L in Xs])/np.sqrt(m)/x.conjugate()
        source=np.vstack(vs)/np.sqrt(m)
        B=sum(Z@adj(Z) for Z in vs)/m
        g=abs(np.trace(adj(target)@Y@source))**2
        qr=np.linalg.norm(Y@source)**2
        pr=np.trace(np.kron(np.eye(m),B)@adj(Y)@Y)
        w=np.trace(B@Y@adj(Y))
        check([g,qr,pr,w],[1,(1-1/m)+W1/G/m,
                            ((1-1/m)*W+W1/m)/G,((1-1/m)*P+P1/m)/G])
    print("Finite coherent marks, m=1 through 4, passed.")
def schmidt():
    # Compare the rational check's scalar formula against independent
    # Pauli-coordinate channel calculations, including the purifying system.
    p=.18
    rho=np.diag([p,1-p])
    v=V[:,0]
    E=np.einsum("iaib->ab",(V@rho@adj(V)).reshape(2,4,2,4))
    B=t*rho+(1-t)*I/2
    A,D=B.diagonal()
    purified=output(np.sqrt(rho))
    R=purified@adj(purified)
    K=v.reshape(2,4)@adj(purified)
    l=(1-np.sqrt(1-4*p*(1-p)*(1-(t/a)**2)))/2
    m=(p+(1-p)*(t/a)**2-l)/(1-2*l)
    for r,w in [(.22,.003),(.23,.009),(.231,.0095)]:
        direct=np.vdot(v,np.kron(power(B,-r),power(E,r+w))@v)
        hilbert=np.linalg.norm(power(B,-r/2)@K@power(R,(r+w-1)/2))**2
        analytic=sum(z*(e/y)**r*e**w for z,e,y in
                     [(a*m,a*(1-l),A),(a*(1-m),a*l,A),(b,b*p,D)])
        check(direct,analytic)
        check(hilbert,analytic)
        print(f"r={r:.3f}, weight={w:.4f}, direct ratio {(direct/D**w).real:.10f}")
def lengths():
    # Force an R,D noncommuting example and both h>0 and h=0.
    src=output(rand((2,2)))
    R=src@adj(src)
    D=np.kron(partial(R,2),I)
    assert np.linalg.norm(R@D-D@R)>1.e-4
    d=1.92
    s=.229
    u=.30
    A=R+u**(1-s)*power(D,s)+u*np.eye(4)
    e,Q=np.linalg.eigh(D)
    h=np.maximum(0,np.ceil(np.log(e/u)/d)).astype(int)
    assert min(h)==0 and max(h)>0
    bvec=np.exp(-s*d*np.arange(max(h)+1)/2)[:,None]
    U=np.kron(np.eye(4),bvec)
    J=U@R@adj(U)+np.kron(D,np.diag(np.exp(-d*np.arange(len(bvec)))))
    F=np.column_stack([np.kron(Q[:,i],np.eye(len(bvec))[h[i]])/bvec[h[i],0]
                       for i in range(4)])@adj(Q)
    check(adj(U)@F,np.eye(4))
    assert min(np.linalg.eigvalsh(2*A-adj(F)@J@F))>0
    assert min(np.linalg.eigvalsh(2*np.exp(s*d)*A/u-adj(F)@F))>0
    print("Noncommuting three-majorant length choices passed.")

def asymmetry():
    # Exact Y*X0=X1 and its perturbation with noncommuting marginals.
    for _ in range(8):
        alpha0=rand((2,2))
        alpha1=rand((2,2))
        alpha1[:,0]+=alpha0[:,1]
        alpha1/=np.linalg.norm(alpha1)
        X0,X1=output(alpha0),output(alpha1)
        B0=partial(X0@adj(X0),2)
        B1=partial(X1@adj(X1),2)
        C=(np.linalg.solve(alpha0,alpha1)).T
        Y=adj(X1@np.linalg.inv(X0))
        check(adj(Y),np.kron(np.eye(2),C))
        chi=np.trace(B1@B1@np.linalg.inv(B0)).real
        check(np.linalg.norm(adj(Y)@X0)**2,1.)
        assert chi<=np.linalg.norm(Y@X1)**2+1.e-9
        for factor in [.0001,.2,2.]:
            Z=Y+factor*rand((4,4))
            g=abs(np.trace(adj(X0)@Z@X1))**2
            w=np.trace(np.kron(B1,I)@Z@adj(Z)).real
            q0=np.linalg.norm(adj(Z)@X0)**2
            q1=np.linalg.norm(Z@X1)**2
            assert np.sqrt(g*chi)<=np.sqrt(q1)+np.sqrt(3*(1-q)/q/b*(q0-g))
            assert np.sqrt(g)<=np.sqrt(w)+np.sqrt(a/b*(q1-g))
    print("Full-span asymmetry and quantitative defects passed.")

def pure_bound():
    for n in range(1,4):
        d=2**n
        ops=[]
        for word in itertools.product(range(4),repeat=n):
            P=np.eye(1)
            weight=1.
            for i in word:
                P=np.kron(P,paulis[i])
                weight*=1-q if i==0 else q/3
            ops.append((P,weight))
        u=rand((d,1))
        Y=rand((d,d))
        B=sum(weight*P@u@adj(u)@P for P,weight in ops)
        Y=Y-np.trace(B@Y)*np.eye(d)
        z=sum(weight*P@Y@P@u for P,weight in ops)
        G=np.linalg.norm(z)**2
        Q=np.trace(B@adj(Y)@Y).real
        W=np.trace(B@Y@adj(Y)).real
        sn=(np.log1p((2*b)**n)-np.log1p(-(b/a)**n))/(n*np.log(a/b))
        assert Q-G>=b**n*(np.linalg.norm(Y)**2+d*G)
        assert G<=Q**(1-sn)*W**sn
        print(f"n={n}, fixed-length exponent {sn:.9f}, explicit Pauli test passed.")

def hardy(weight, degree=14, samples=128):
    # Minimize a finite Fourier section of the quadratic boundary integral.
    vals=np.array([weight(np.exp(2j*np.pi*i/samples)) for i in range(samples)])
    coeff=np.fft.fft(vals,axis=0)/samples
    dim=len(coeff[0])
    k=np.arange(degree+1)
    blocks=coeff[k[:,None]-k[None,:]]
    H=blocks.transpose(0,2,1,3).reshape(((degree+1)*dim,)*2)
    check(H,adj(H))
    return H[:dim,:dim]-H[:dim,dim:]@np.linalg.solve(H[dim:,dim:],H[dim:,:dim])

def circle():
    # For W=F* M F with F(z)=I+z C and small C, F^-1 is analytic
    # on the closed disc. The exact minimum is M on constant inputs.
    C=.14*rand((2,2))
    D=.13*rand((2,2))
    M=np.array([[1.,.23j],[-.23j,1.2]])
    N=np.array([[1.5,.1],[.1,.6]])
    W=lambda z: adj(I+z*C)@M@(I+z*C)
    Z=lambda z: adj(I+z*D)@N@(I+z*D)
    check(hardy(W),M)
    check(hardy(Z),N)
    check(hardy(lambda z: np.kron(W(z),Z(z))),np.kron(M,N))
    check(hardy(lambda z: np.linalg.inv(W(z.conjugate()))),np.linalg.inv(M))
    # Reflection matters for a nonnormal analytic factor.
    assert np.linalg.norm(hardy(lambda z: np.linalg.inv(W(z)))-np.linalg.inv(M))>1.e-5
    # The two different placements in the figure.
    A=np.diag([4.,.25])
    B=np.array([[1.25,.75],[.75,1.25]])
    def midpoint(X,Y):
        P=power(X,.5)
        inv=np.linalg.inv(P)
        return P@power(inv@Y@inv,.5)@P
    U=power(midpoint(A,B),.5)
    F=midpoint(power(A,.5),power(B,.5))
    for h,expected in [(U,.2),(F,1/(3*np.sqrt(2)))]:
        check(np.linalg.det(h),1.)
        check(h[0,1]/(h[0,0]-h[1,1]),expected)
    diff=np.linalg.eigvalsh(U-F)
    assert diff[0]<0<diff[1]
    print("Hardy quadratic tests, reflection control and circle example passed.")

def rectangular():
    # Verify the nine terms and vectorization orientation on complex data.
    a0,a1=rand((2,2)),rand((2,2))
    X0,X1=output(a0),output(a1)
    R0,R1=X0@adj(X0),X1@adj(X1)
    B0,B1=partial(R0,2),partial(R1,2)
    K=X0@adj(X1)
    r,s=.37,.19
    u0,u1=.61,.42
    t=np.array([0.,1-s,1.])
    As=[[R,power(np.kron(B,I),s),np.eye(4)] for R,B in [(R0,B0),(R1,B1)]]
    A0=sum(z*u0**t[j] for j,z in enumerate(As[0]))
    A1=sum(z*u1**t[j] for j,z in enumerate(As[1]))
    Y=np.linalg.solve(A0,K)@np.linalg.inv(A1)
    S=sum(u0**t[j]*u1**t[k]*np.trace(x@Y@y@adj(Y))
          for j,x in enumerate(As[0]) for k,y in enumerate(As[1]))
    check(S,np.trace(A0@Y@A1@adj(Y)))
    check(S,np.trace(adj(K)@Y))
    v=rand((2,))
    T=(V@v).reshape(2,4)
    H=power(B1,-r/2)@T@adj(X1)
    M=np.linalg.inv(A1)
    lhs=np.trace(adj(H)@H@M)
    tmat=adj(X1)@M@X1
    expectation=lambda z: np.vdot(V@v,np.kron(power(B1,-r),z)@V@v)
    check(lhs,expectation(tmat.T))
    assert abs(lhs-expectation(tmat))>1.e-6
    print("Nine costs, vectorization and transpose control passed.")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to verify the identities.")
    gauss()
    marks()
    schmidt()
    lengths()
    asymmetry()
    pure_bound()
    circle()
    rectangular()
    print("All finite numerical checks passed.")

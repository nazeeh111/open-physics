"""Independent numerical checks on random complex codes and broadcaster controls."""
import numpy as np
from itertools import product

rng = np.random.default_rng(25119)
I = np.eye(2,dtype=complex)
X,Y,Z = (np.diag([1],1)+np.diag([1],-1),np.array([[0,-1j],[1j,0]]),np.diag([1,-1]))
P = np.array([X,Y,Z])
h = 1/np.sqrt(2)

def unit():
    v=rng.normal(size=3)
    return v/np.linalg.norm(v)

def sig(v):
    return np.einsum('i,ijk->jk',v,P)

def sign_and_norm(A):
    w,v = np.linalg.eigh(A)
    return (v*np.where(w>=0,1,-1))@v.conj().T, sum(abs(w))/2

def isometry(d):
    A = rng.normal(size=(d,2))+1j*rng.normal(size=(d,2))
    return np.linalg.qr(A)[0]

def apply(code,n,t):
    d = 2**n
    rho = np.einsum('ai,bj->iajb',code,code.conj()).reshape(2*d,2*d)/2
    # Evaluate all physical Pauli errors with their actual probabilities.
    noisy = np.zeros_like(rho)
    for word in product(range(4),repeat=n):
        u,p = I,1
        for g in word:
            u=np.kron(u,I if g==0 else P[g-1])
            p*=(1+3*t)/4 if g==0 else (1-t)/4
        noisy += p*(u@rho@u.conj().T)
    return noisy

def projected_code(omega,u,v):
    # Use a spectral projector of H rather than an explicit Jordan decoder.
    # Every eigenvalue above a has a Bell eigenvector on a disjoint qubit.
    d = omega.shape[0]//2
    H = np.zeros_like(omega)
    total = 0
    for axis in (u,v):
        D=sig(axis)
        Nsigma = 2*np.einsum('ij,iajb->ab',D,omega.reshape(2,d,2,d))
        A,r=sign_and_norm(Nsigma)
        H += np.kron(D.T,A)/2
        total+=r/2
    a=np.sqrt((1+abs(u@v))/2)
    assert abs(np.trace(H@omega)-total)<2e-12
    eig,vec=np.linalg.eigh(H)
    high=vec[:,eig>a+1e-10]
    Y=high@high.conj().T
    slack=np.eye(d)/2-np.trace(Y.reshape(2,d,2,d),axis1=0,axis2=2)
    assert np.linalg.eigvalsh(slack)[0] > -2e-11
    M=Y+np.kron(I/2,slack)
    assert np.linalg.eigvalsh(M)[0] > -2e-11
    assert np.linalg.eigvalsh(a*np.eye(2*d)+(1-a)*M-H)[0] > -2e-11
    score=np.trace(M@omega).real
    assert total <= a+(1-a)*score+2e-11
    return int(high.shape[1]>0)

def broadcasters():
    # Check the signed assignment with the preferred direction.
    for e in np.linspace(0,1,65):
        r=np.sqrt(1+e/4)
        alpha=1/(1+r+np.sqrt(2*r))
        s,k=1-alpha,1-r*alpha
        assert abs(s*s+k*k-1)<1e-14
        assert alpha/2 <= (1-h)/2-e/128+1e-15
        axis=unit()
        S=k*np.eye(3)+(s-k)*np.outer(axis,axis)
        for _ in range(64):
            x,y=unit(),unit()
            J=(1+x@(S@S)@y)*I+sig(S@(x+y))
            assert np.linalg.eigvalsh(J)[0]>-2e-14
            c=abs(axis@x)
            R=1-e*(1-np.sqrt((1+c)/2))
            assert R*np.linalg.norm(x-S@x)<=alpha+1e-14
    # A false enlargement of the disk, rejected on two perpendicular axes.
    bad=h+1e-5
    assert np.linalg.eigvalsh(I+bad*(X+Z))[0]<0
    print('4160 separate-effect and distance tests, plus a negative control, passed.')

def clones():
    phi=I/np.sqrt(2)
    count=0
    for ratio in [0,.25,.75,1,2,3,9]:
        x=1/np.sqrt(1+ratio+ratio**2)
        y=ratio*x
        a,b=1-y*y,1-x*x
        assert abs(a*a+a*b+b*b-(a+b))<1e-14
        for _ in range(6):
            v=isometry(2)[:,0]
            rho=np.outer(v,v.conj())
            w=x*np.einsum('a,bc->abc',v,phi)+y*np.einsum('b,ac->abc',v,phi)
            A=np.einsum('abc,dbc->ad',w,w.conj())
            B=np.einsum('abc,adc->bd',w,w.conj())
            assert np.max(abs(A-(a*rho+(1-a)*I/2)))<2e-14
            assert np.max(abs(B-(b*rho+(1-b)*I/2)))<2e-14
            count+=1
    print(f'{count} asymmetric cloner tests passed.')

def pair():
    # The first factor uses the one-site disk rule on a +Z input.
    # At the outer symmetric endpoint it is block positive. Its tensor
    # square fails both receivers' Bell test.
    S=sum(np.kron(a,a) for a in P)
    W=(np.eye(4)+h*(np.kron(Z,I)+np.kron(I,Z))+h*h*S)/4
    assert np.linalg.eigvalsh(W)[0]<0
    for _ in range(256):
        a,b=isometry(2)[:,0],isometry(2)[:,0]
        v=np.kron(a,b)
        assert (v.conj()@W@v).real>-2e-14
    plus=np.array([0,1,1,0])/np.sqrt(2)
    minus=np.array([0,1,-1,0])/np.sqrt(2)
    v=np.kron(plus,minus).reshape(2,2,2,2).transpose(0,2,1,3).ravel()
    p=v@np.kron(W,W)@v
    assert abs(p+1/64)<2e-14
    print('Outer-disk tensor-square negative control passed. Joint value = -1/64.')

def covariance():
    # Finite pairwise-compatible lists include a planar trine and
    # six icosahedral lines. They stress the diagonal correction.
    z=(1+np.sqrt(5))/2
    trine=np.array([[1.,0,0],[-.5,np.sqrt(3)/2,0],[-.5,-np.sqrt(3)/2,0]])
    ico=np.array([[0,1,z],[0,-1,z],[1,z,0],[-1,z,0],[z,0,1],[z,0,-1]])
    ico/=np.linalg.norm(ico[0])
    sets=[trine,ico]
    for _ in range(120):
        sets.append(np.array([unit() for _ in range(rng.integers(2,7))]))
    count=0
    for points in sets:
        # Scale unit directions exactly to their first pair boundary.
        m=min(abs(a@b) for i,a in enumerate(points) for b in points[:i])
        points=points/np.sqrt(1+np.sqrt(1-m*m))
        assert all(np.linalg.norm(x+y)+np.linalg.norm(x-y)<=2+1e-12
                   for x in points for y in points)
        for p0 in [np.ones(len(points))]+[rng.random(len(points))**4 for _ in range(8)]:
            p=p0/sum(p0)
            C=(points.T*p)@points
            T=np.trace(C)
            assert T*T-np.trace(C@C) <= (1-T)**2*5/6+1e-13
            w,V=np.linalg.eigh(C)
            a=max(.5,w[-1]/T)
            s,k=np.sqrt(a),np.sqrt(1-a)
            S=k*np.eye(3)+(s-k)*np.outer(V[:,-1],V[:,-1])
            cost=sum(p*np.sum((points-points@S)**2,axis=1))
            assert cost<=(1-h)**2/(1+np.sqrt(3/5))+1e-13
            count+=1
    print(f'{count} covariance bounds passed.')

def main():
    clones()
    pair()
    broadcasters()
    covariance()
    nontrivial=count=0
    for n in range(1,5):
        for t in (2/3,10127/15000,169/250,.88,.98,1.):
            for _ in range(3):
                code=isometry(2**n)
                rho=apply(code,n,t)
                for _ in range(8):
                    nontrivial+=projected_code(rho,unit(),unit())
                    count+=1
    print(f'{count} decoder tests passed, including {nontrivial} nonempty top projectors.')

if __name__ == '__main__':
    main()

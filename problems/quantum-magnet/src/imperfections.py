"""Spectrally recalculated four-qubit Davies stress test.

All odd-weight terms reverse under spin flip, so ordered gaps occur in mirror
pairs. Equal field magnitudes also leave an exact central doublet. Check the
minimum separation of the symmetry classes rather than blindly rounding.
"""
import math,json
from itertools import product
import numpy as np
from scipy.linalg import eigh,expm
from scipy.special import expit
from quantum import op,encoded,bellbasis,projector,tensor,I,Compact,ROOT
from tetra import corrections
J=1.
gap=2/3
axes=[op(p<<i,4) for i in range(4) for p in (1,17,16)]
def lower(delta,beta,t,field=True):
    s=delta/(gap-delta)
    r=12*(4*s*s+math.exp(-beta*(gap-2*delta)))
    shift=delta**2/(gap-2*delta) if field else delta
    bound=max(0.,(1-s*s)*math.exp(-r*t/2)*math.cos(min(t*shift,math.pi/2))-s*s)**2
    return bound,math.exp(-r*t)
def solve(H,beta,t,psi,decoder,equal,cross=False):
    E,U=eigh(H);Q=U[:,:2]@U[:,:2].conj().T
    assert np.max(abs(E+E[::-1]-4/3))<1e-12
    G=E[:,None]-E[None,:]
    # Use signed formal letters for the mirrored eigenvalues.  With four
    # equal field lengths the sum has a six-dimensional nullspace while the
    # centered check Hamiltonian has rank four. Their common kernel has dim >=2.
    n=7 if equal else 8
    if equal:
        assert np.max(abs(E[7:9]-2/3))<1e-12
    letter=np.vstack([-np.eye(n,dtype=int),np.zeros((16-2*n,n),int),np.eye(n,dtype=int)[::-1]])
    gr={}
    for i,j in np.ndindex(16,16):
        gr.setdefault(tuple(letter[i]-letter[j]),[]).append((i,j))
    orbits=list(gr.values())
    assert sum(map(len,orbits))==256
    spacing=float(np.min(np.diff(sorted(G[o[0]] for o in orbits))))
    assert spacing>1e-12,(spacing,E)
    assert max(abs(G[o[0]]-G[u]) for o in orbits for u in o)<1e-13
    P=np.array([U.conj().T@R@U for R in axes])
    overlap=[np.linalg.norm(M[:2,:2],2) for M in P]
    same=np.all(letter[:,None,:]==letter[None,:,:],axis=2)
    K=np.einsum('azj,azk,zk->jk',P.conj(),P,expit(-beta*G))*same
    assert np.max(abs(K-K.conj().T))<1e-11
    no_rate=K.diagonal().real
    w=np.exp(-beta*(E-E.min()))
    # Density matrices split by equal transition frequencies. Include the
    # entire degenerate zero subspace in the loss and gain terms.
    blocks=[]
    for o in orbits:
        ii,jj=np.array(o).T
        T=np.zeros((len(o),len(o)),complex)
        for z,(i,j) in enumerate(o):
            T[z,:]=np.sum(P[:,i,ii]*P[:,j,jj].conj(),axis=0)*expit(-beta*G[i,ii])
            T[z,:]-=.5*(K[i,ii]*(jj==j)+(ii==i)*K[jj,j])
            T[z,z]-=1j*G[i,j]
        if (0,0) in o: assert np.linalg.norm(T@(w[ii]*(ii==jj)))<1e-11
        blocks.append((ii,jj,expm(t*T)))
    if cross:
        # Build every resolved jump separately and compare the full generator.
        # Compare against a single dense exponential on all system operators.
        Id=np.eye(16); L=-1j*np.diag(G.ravel())
        for o in orbits:
            ii,jj=np.array(o).T
            for M in P:
                A=np.zeros_like(M); A[ii,jj]=M[ii,jj]*math.sqrt(expit(-beta*G[o[0]]))
                Q2=A.conj().T@A
                L+=np.kron(A,A.conj())-.5*np.kron(Q2,Id)-.5*np.kron(Id,Q2.T)
        direct=expm(t*L)
        reduced=np.zeros_like(L)
        for ii,jj,T in blocks:reduced[np.ix_(16*ii+jj,16*ii+jj)]=T
        diff=float(np.max(abs(direct-reduced)))
        assert diff<5e-11,diff
    else:diff=None
    rho=projector(psi);density=np.empty_like(rho)
    for a in [slice(0,16),slice(16,32)]:
        for b in [slice(0,16),slice(16,32)]:
            p=U.conj().T@rho[a,b]@U
            q=np.empty_like(p)
            for ii,jj,T in blocks:q[ii,jj]=T@p[ii,jj]
            density[a,b]=U@q@U.conj().T
    assert abs(density.trace()-1.)<1e-10 and np.linalg.eigvalsh(density).min()>-1e-9
    residual=np.linalg.norm(H@U-U*E)
    f=float(np.trace(decoder@density).real)
    bare=float(np.vdot(psi,density@psi).real)
    nj=U@expm(t*(-1j*np.diag(E)-.5*K))@U.conj().T
    nojump=float(abs(np.vdot(psi,tensor(I,nj)@psi))**2)
    assert f>=bare-1e-10 and bare>=nojump-1e-10
    return dict(Fe=f,bare=bare,no_jump_overlap=nojump,spacing=spacing,
                max_low_rate=float(max(no_rate[:2])),max_low_overlap=float(max(overlap)),
                max_band_energy=float(max(abs(E[:2]))),band_projector=Q,eigen_residual=float(residual),direct_error=diff)
def main():
    m=Compact('tetra')
    P=[op(u,4) for u in m.terms]
    H0=sum((np.eye(16)-A)/6 for A in P)
    Q0=(np.eye(16)+P[0])@(np.eye(16)+P[1])@(np.eye(16)+P[2])/8
    psi=encoded('tetra')
    B,_=bellbasis(m)
    decode=B[:,[m.label(p) for p in corrections]]
    decoder=decode@decode.conj().T
    data={'model':'tetra','betaJ':16.,'t':40.,'rows':[]}
    for equal,seed in product([True,False],range(45162,45194)):
        rng=np.random.default_rng(seed)
        V=np.zeros_like(H0)
        strengths=np.ones(4)/4 if equal else rng.dirichlet([3]*4)
        for i in range(4):
            a=rng.normal(size=3);a/=np.linalg.norm(a)
            V+=sum(u*op(v<<i,4) for u,v in zip(a,[1,17,16]))*strengths[i]
        assert abs(np.linalg.norm(V,2)-1)<1e-12 and np.linalg.norm(Q0@V@Q0)<1e-12
        for delta in [.001,.002,.004,.005,.01,.02,.05]:
            lower_bare,calibrated=lower(delta,16.,40.)
            x=solve(H0+delta*V,16.,40.,psi,decoder,equal,seed==45162 and delta==.005)
            x['sine']=float(np.linalg.norm((np.eye(16)-Q0)@x.pop('band_projector'),2))
            s=delta/(gap-delta)
            assert x['sine']<=s+1e-11 and x['max_low_overlap']<=2*s+1e-11
            assert x['max_low_rate']<=12*(4*s*s+math.exp(-16*(gap-2*delta)))+1e-10
            assert x['max_band_energy']<=delta**2/(gap-2*delta)+1e-10
            assert x['no_jump_overlap']>=lower_bare-1e-10
            data['rows'].append(dict(equal=equal,seed=seed,delta=delta,lower=lower_bare,calibrated=calibrated,**x))
    for d in sorted(set(r['delta'] for r in data['rows'])):
        u=[r for r in data['rows'] if r['delta']==d]
        print(d,u[0]['lower'],min(r['Fe'] for r in u),np.mean([r['Fe'] for r in u]),min(r['spacing'] for r in u))
    (ROOT/'runs'/'imperfections.json').write_text(json.dumps(data,indent=1)+'\n')
if __name__=='__main__':main()

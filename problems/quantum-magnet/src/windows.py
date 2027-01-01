"""Regression tests for the noncommuting symmetry comparison.

Genuine four-spin gauge terms fail to commute. The experiment uses one
unmeasured gauge state during storage, with one tracing-out operation at
readout. A norm bound covers every possible terminal recovery on this input.
"""
import json,math
from itertools import product
from pathlib import Path
import numpy as np
from scipy.linalg import expm, eigh
from scipy.special import expit
from unresolved import adj,powm,lindblad,vec
from bulk import X,Y,Z,I,tensor
ROOT=Path(__file__).resolve().parents[1]
def op(p,j,n=4):return tensor([p if k==j else I for k in range(n)])
def norm(a):return float(np.linalg.norm(a,ord=2))
def trace_norm(a):return float(np.linalg.svd(a,compute_uv=False).sum())
def channel():
    D=np.eye(16)
    xs,zs=([op(p,i) for i in range(4)] for p in [X,Z])
    axes=xs+zs
    terms=[-.71*xs[0]@xs[1],-.39*xs[2]@xs[3],-.48*zs[0]@zs[2],-.24*zs[1]@zs[3]]
    H=sum(terms)
    U=xs[0]@xs[2];logical=zs[0]@zs[1]
    assert norm(terms[0]@terms[2]-terms[2]@terms[0])>.1
    assert norm(U@logical+logical@U)<1.e-14 and norm(H@U-U@H)<1.e-14
    plus=eigh(U)[1][:,8:]
    E,W=eigh(adj(plus)@H@plus)
    W=plus@W
    # Canonical tensor order: logical, gauge.
    V=np.column_stack([W,logical@W])
    assert norm(adj(V)@U@V-np.kron(Z,np.eye(8)))<1.e-12
    assert norm(adj(V)@H@V-np.diag(np.tile(E,2)))<1.e-12
    E=np.tile(E,2)
    cost=E[:,None]-E[None,:]
    def rotate(A):return adj(V)@A@V
    # Compute the maximum changed interaction sum before the last flip.
    B=sum(norm(xs[0]@h@xs[0]-h) for h in terms)
    Ut=rotate(U)
    cases=[]
    for beta in [0.5,2.,5.]:
        td=np.exp(-beta*E);td/=td.sum();t=np.diag(td)
        tw=np.diag(np.sqrt(td));iw=np.diag(1/np.sqrt(td))
        for typ in ['resolved','filtered']:
            fields=[rotate(p) for p in axes]
            if typ=='resolved':
                gaps=np.unique(np.round(cost,10))
                assert min(np.diff(gaps))>1.e-7
                jumps=[]
                for P in fields:
                    for g in gaps:
                        A=P*(abs(cost-g)<1.e-8)
                        if np.linalg.norm(A)>1.e-10:jumps.append(A*np.sqrt(expit(-beta*cost)))
                K=np.zeros_like(t)
            else:
                filter_g=np.exp(-beta*cost/4)/np.cosh(beta*cost/2)
                Jterms=[filter_g*rotate(h) for h in terms]
                assert norm(sum(Jterms)-np.diag(E))<1.e-11
                jumps=[filter_g*P for P in fields]+Jterms
                C=sum(adj(A)@A for A in jumps)
                r=np.sqrt(td)
                K=-.5j*C*(r[:,None]-r[None,:])/(r[:,None]+r[None,:])
            L=lindblad(16,jumps,K)
            kms_res=np.linalg.norm(L@np.kron(tw,tw)-np.kron(tw,tw)@adj(L))
            L+=lindblad(16,[],np.diag(E))
            R=np.kron(Ut.conj(),Ut)
            cov=norm(L@R-R@L)
            stationary=np.linalg.norm(L@vec(t))
            print('checks',beta,typ,cov,kms_res,stationary,flush=True)
            assert max(cov,kms_res,stationary)<1.e-10,(cov,kms_res,stationary)
            # Optimal weighted comparison constant, by the full quadratic form.
            def comm(J):return np.kron(D,J)-np.kron((iw@J@tw).T,D)
            C=comm(Ut)
            G=sum(adj(T)@T for T in map(comm,jumps))
            e,Q=eigh(G)
            assert e[0]>-1.e-10 and e[1]>1.e-8 and e[0]<1.e-10
            assert np.linalg.norm(C@Q[:,0])<1.e-8
            const=norm(C@(Q[:,1:]/np.sqrt(e[1:])))**2
            assert np.linalg.eigvalsh(const*G-adj(C)@C)[0]>-1.e-8
            # Logical Bell half and a nonstationary pure gauge vector.
            plus_x=np.array([1.,1.])/np.sqrt(2)
            plus_y=np.array([1.,1j])/np.sqrt(2)
            chi=tensor([plus_x,plus_y,plus_x,np.array([1.,0.])])
            a=adj(W)@chi
            assert np.linalg.norm(W@a-chi)<1.e-12 and abs(np.linalg.norm(a)-1)<1.e-12
            gauge=np.outer(a,a.conj())
            basis=np.eye(2)
            inputs=np.column_stack([vec(np.kron(np.outer(u,v),gauge))/2 for u in basis for v in basis])
            bell=np.array([1.,0,0,1.])/np.sqrt(2)
            points=[]
            for time in [0.,.2,1.,5.,20.]:
                out=expm(time*L)@inputs
                joint=np.block([[out[:,2*i+j].reshape((16,16),order='F') for j in range(2)] for i in range(2)])
                assert abs(joint.trace()-1)<1.e-9 and np.linalg.eigvalsh(joint)[0]>-1.e-9
                assert norm(np.trace(joint.reshape(2,16,2,16),axis1=1,axis2=3)-I/2)<1.e-9
                Wref=np.kron(Z,D);Us=np.kron(I,Ut)
                assert norm(Wref@joint@Wref-Us@joint@Us)<1.e-9
                bound=.5+trace_norm(joint-Us@joint@Us)/4
                readout=np.trace(joint.reshape(4,8,4,8),axis1=1,axis2=3)
                Fe=float(np.vdot(bell,readout@bell).real)
                assert Fe<=bound+1.e-9 and bound<=1+1.e-9
                points.append(dict(time=time,gauge_trace_readout=Fe,all_recovery_upper=bound))
            cases.append(dict(bath=typ,beta=beta,jumps=len(jumps),form_constant=const,covariance=cov,
                              kms=float(kms_res),stationarity=float(stationary),records=points))
    return dict(operator_cost=B,zero_input_state='|+X,+Y,+X,0>',cases=cases)

def bins():
    # A parity symmetry with generally simple spectrum. Verify BOTH endpoint
    # errors and the translated projection identity across off-diagonal modes.
    rng=np.random.default_rng(109917)
    n=3;I8=np.eye(8)
    terms=[.7*op(Z,i,n) for i in range(n)]
    for j in range(n):
        for p,q in [(X,Y),(X,X),(Y,Y)]:
            terms.append(rng.uniform(-.8,.8)*op(p,j,n)@op(q,(j+1)%n,n))
    H=sum(terms)
    E,U=eigh(H)
    def rotate(a):return adj(U)@a@U
    word=[rotate(op(Z,j,n)) for j in range(n)]
    target=word[2]@word[1]@word[0]
    assert norm(target@np.diag(E)-np.diag(E)@target)<1.e-11
    windows=tests=0;worst=leak=0.
    for R in [.12,.46,1.42,2.75]:
        for k in range(math.floor(E.min()),math.floor(E.max())+1):
            for a,b in product(range(8),repeat=2):
                if not k<=E[b]<k+1:continue
                nu=E[a]-E[b]
                O=np.zeros((8,8));O[a,b]=1.
                # Shift each inclusion test back to the initial interval.
                def mask(v,margin):
                    e=E-v
                    return np.diag(((k-margin<=e)&(e<k+1+margin)).astype(float))
                F,G=mask(0,0),mask(nu,0);P,Q=mask(0,R),mask(nu,R)
                assert norm(Q@O-O@P)==0 and norm(G@O-O@F)==0
                def make(J,r):
                    return [J,word[0],r,word[1],r,word[2],J]
                lo=make(F,P);hi=make(G,Q)
                A=D=I8
                for x,y in zip(lo,hi):A=x@A;D=y@D
                leak=max(leak,norm(A-target@F))
                C=0;before=I8
                for z,(x,y) in enumerate(zip(lo,hi)):
                    if z%2:
                        truncated=x*(abs(E[:,None]-E[None,:])<=2*R+1+1.e-12)
                        after=I8
                        for u in hi[z+1:]:after=u@after
                        C=C+after@(truncated@O-O@truncated)@before
                    before=x@before
                worst=max(worst,norm(D@O-O@A-C))
                windows+=1;tests+=3
    assert worst<1.e-11 and leak>.1
    return dict(windows=windows,compressed_steps=tests,max_residual=worst,max_word_error=leak)

def phase_checks():
    # A ring of four bits. Edge shifts are twisted by arbitrary real phases,
    # including different scalar fourth powers on the two orbits.
    rng=np.random.default_rng(20712)
    ids=np.arange(16);eye=np.eye(16)
    parity=np.array([(-1)**int(i).bit_count() for i in ids])
    K=np.diag(parity)
    def twirl(O,u):return (O+u@O@adj(u))/2
    errors=[]
    for eps in [0,1.e-12,.13,.731]:
        phase=np.diag(np.exp(1j*rng.normal(size=16)))
        edges=[(1<<j)^(1<<((j+1)%4)) for j in range(4)]
        shifts=[phase@eye[:,ids^t]@adj(phase)@np.diag(np.exp(1j*eps*(j+1)*parity))
                for j,t in enumerate(edges)]
        # There are exactly two orbit labels separated by the all-Z clock.
        assert all(norm(A@B-B@A)<1.e-11 for A in shifts for B in shifts+[K])
        def project(O):
            v=twirl(O,K)
            for A in shifts:v=twirl(v,A)
            return v
        def rand():return rng.normal(size=(16,16))+1j*rng.normal(size=(16,16))
        o,q=project(rand()),project(rand())
        assert abs(np.trace(o)-np.trace(project(o)))<1.e-10
        err=max(norm(o@q-q@o),norm(o-project(o)),max(norm(o@a-a@o) for a in shifts+[K]))
        assert err<1.e-10
        errors.append(float(err))
    return dict(cosets=2,orbit_size=8,max_twirl_error=max(errors),tests=len(errors))

if __name__=='__main__':
    data={'bins':bins(),'phases':phase_checks(),'compass':channel()}
    print(data['bins'],data['phases'])
    for a in data['compass']['cases']:print(a['bath'],a['beta'],a['form_constant'],a['records'][-1])
    (ROOT/'runs'/'windows.json').write_text(json.dumps(data,indent=2)+'\n')

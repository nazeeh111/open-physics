"""Finite consistency tests for positive Gibbs mixtures and damaged strips.

Every cluster selection, availability mask and frequency assignment here is
a finite model. The asymptotic estimates are proved in the paper.
"""
from itertools import product
import math,json
from pathlib import Path
import numpy as np
from scipy.linalg import expm,eigh
from unresolved import adj,powm,kms,lindblad,vec
ROOT=Path(__file__).resolve().parents[1]
I=np.eye(2);Z=np.diag([1.,-1.]);X=np.array([[0.,1.],[1.,0.]])
Y=1j*X@Z
def tensor(seq):
    out=1
    for a in seq:out=np.kron(out,a)
    return out
def norm(a):return np.linalg.norm(a,ord=2)
def subsets(v):
    w=v
    while True:
        yield w
        if not w:break
        w=(w-1)&v

def mixture(seed=8712,n=5,b=.07,beta=.71):
    """Open Ising reference, overlapping neighborhoods, noncommuting fields."""
    rng=np.random.default_rng(seed)
    allbits=(1<<n)-1
    eye=np.eye(1<<n)
    def bits(a):return [j for j in range(n) if a>>j&1]
    def core(i,p):return tensor([p if j==i else I for j in range(n)][::-1])
    def enlarge(a,r):
        return sum(1<<i for i in range(n) if any(abs(i-j)<=r for j in bits(a)))
    def components(a):
        result=[]
        while a:
            c=a&-a
            while (d:=enlarge(c,2)&a)!=c:c=d
            result.append(c)
            a^=c
        return result
    z=[core(i,Z) for i in range(n)]
    terms=[rng.uniform(.35,1.1)*(eye-z[i]@z[i+1])/2 for i in range(n-1)]
    H0=sum(terms)
    fields=[]
    for i in range(n):
        w=rng.normal(size=3);w*=.006/np.linalg.norm(w)
        fields.append(sum(x*core(i,p) for x,p in zip(w,[X,Y,Z])))
    assert norm(H0@sum(fields)-sum(fields)@H0)>1.e-4
    g=expm(beta*H0/2)
    P=[];W=[];C=[];Q={};minprob=1.;maxswap=0.
    for a in range(1<<n):
        h=H0+sum(fields[j] for j in bits(a))
        y=g@expm(-beta*h)@g
        P.append(y)
        w=y-sum(W[x] for x in subsets(a) if x!=a)
        if not a:w=eye
        W.append(w)
        C.append(components(a))
        if len(C[a])==1:
            q=eye+w/b**a.bit_count()
            Q[a]=q
            maxswap=max(maxswap,norm(q-eye))
            assert np.linalg.eigvalsh(q)[0]>.7
    def neg(U):return sum((-1)**len(C[s])*b**s.bit_count() for s in subsets(U))
    prob=[b**s.bit_count()*neg(allbits^enlarge(s,2)) for s in range(1<<n)]
    assert min(prob)>0 and abs(sum(prob)-1)<1e-12
    # Verify the inclusion probability of every given collection.
    for s in range(1<<n):
        p=sum(v for a,v in enumerate(prob) if set(C[s])<=set(C[a]))
        assert abs(p-b**s.bit_count())<1e-12
    items=[];factorization=diag_error=0.;ratio=0.
    for a in range(1<<n):
        w=eye;q=eye
        for c in C[a]:w=w@W[c];q=q@Q[c]
        factorization=max(factorization,norm(w-W[a]))
        items.append(prob[a]*q)
        # Diagonalize the core independently for each configuration of the
        # other coordinates. Check eigenvalue matching on each matrix block.
        for c in C[a]:
            held=allbits^c
            ht=sum(terms[i] for i in range(n-1) if (3<<i)&c)
            D=expm(-beta*ht/2);A=D@Q[c]@D
            approx=np.zeros_like(A)
            for u in subsets(held):
                block=[u|x for x in subsets(c)]
                key=np.ix_(block,block)
                approx[key]=A[key]
                top=np.linalg.eigvalsh(A[key])
                base=np.sort(np.diag(D@D)[block])
                ratio=max(ratio,float(np.max(abs(top/base-1)))-norm(Q[c]-eye))
            diag_error=max(diag_error,norm(A-approx))
    residual=norm(sum(items)-P[-1])
    assert max(factorization,diag_error,residual,ratio)<1e-8
    # Worst possible relative weight on the large-cluster part, not just
    # the average thermal fraction. Use a generalized eigenvalue problem.
    bad=[]
    for r in range(1,n):
        M=sum(items[a] for a in range(1<<n) if any(c.bit_count()>r for c in C[a]))
        worst=eigh(M,P[-1],eigvals_only=True)[-1]
        direct=0.
        for c in Q:
            if c.bit_count()<=r:continue
            bnd=max(prob[a]/prob[a^c] for a in range(1<<n) if c in C[a])
            direct+=bnd*norm(Q[c])
        assert worst<=direct+1.e-12
        bad.append([float(worst),float(direct)])
    return dict(seed=seed,clusters=len(Q),collections=len(items),max_factor_discrepancy=float(factorization),
                max_norm_shift=float(maxswap),reconstruction=float(residual),
                block_error=float(diag_error),order_slack=float(ratio),operator_tails=bad)

def cuts(m):
    # Propagate from top to bottom by B. Inverse transport is local on
    # this test ring. A nonzero at a lower layer needs a nonzero successor.
    w=3;h=4
    B=np.array([[1,1,0],[0,1,1],[1,0,0]])
    assert round(np.linalg.det(B))==1
    words=np.array(list(product(range(m),repeat=w)))[1:]
    layer=[words]
    for _ in range(h-1):layer.append(layer[-1]@B.T%m)
    pulled=np.stack(layer[::-1],axis=1)
    paths=[p for p in product(range(w),repeat=h) if all(B[p[j],p[j+1]] for j in range(h-1))]
    k=(h+1)//2;n=0;all_rows_dirty=0;ratio=0.;tight=0.;failed=0;proper=0.
    for mask in range(1<<(h*w)):
        good=np.array([(mask>>j)&1 for j in range(h*w)]).reshape(h,w)
        space=np.zeros_like(good);space[0]=good[0]
        for j in range(1,h):
            space[j]=good[j]+np.array([min(space[j-1][B[:,i]>0]) for i in range(w)])
        length=min(space[-1])
        assert length==min(sum(good[j,p[j]] for j in range(h)) for p in paths)
        if length<k:
            failed+=1
            proper+=int(np.any(((pulled!=0)*good).sum(axis=(1,2))==0))
            continue
        n+=1
        all_rows_dirty+=int(all(x.sum()<w for x in good))
        tight+=int(length==k)
        for j in range(1,k+1):
            chosen=(space==j)&(good>0)
            assert np.all(np.any(pulled[:,chosen]!=0,axis=1))
        for u in (.73,.93):
            actual=(((1-u)**((pulled!=0)*good).sum(axis=(1,2)))).sum()
            bound=math.expm1(w*h*math.log1p((m-1)*(1-u)**k))
            assert actual<=bound+1.e-10
            ratio=max(ratio,actual/bound)
    assert n>0 and proper>0 and all_rows_dirty>0
    return dict(m=m,masks=n+failed,crossings=len(paths),valid=n,tight=tight,damaged_every_row=all_rows_dirty,
                negatives_with_hidden_character=proper,max_fourier_to_bound=float(ratio))

def seams():
    # Two rows over Z/4 with aggregate in (Z/2)^2.
    m=4;u=.9
    z=np.array(list(product(range(m),repeat=4)),int)
    def key(a):return (a%m)@np.array([64,16,4,1])
    def H(a):return ((a[...,:2]-a[...,2:][...,::-1])%2)@np.array([2,1])
    D=np.array([[0,0,1,2],[1,2,0,0],[1,0,0,0],[0,0,1,0]])
    kernel=np.count_nonzero(key(z@D.T)==0)
    assert kernel==4
    r=np.array([1,1,0,0]);offset=np.array([2,0,1,1])
    v=np.repeat(z,len(z),axis=0);t=np.tile(z,(len(z),1));vp=(v+r+t@D.T)%m
    n=0;problems=0;ratio=0.
    for good in [[1,1,0,0],[1,0,1,0],[0,1,0,1],[0,0,1,1]]:
        good=np.array(good)
        pi=np.where(good,np.where(z==0,1-u+u/m,u/m),z==0).prod(axis=1)
        mu=np.bincount(H(z),weights=pi,minlength=4)
        assert mu.min()>.125 and mu.max()<.375
        mass=pi[key(v)]*pi[key(vp)]*mu[H(v-offset)]/(mu[H(v)]*mu[H(vp)]*kernel)
        assert abs(mass.sum()-1)<1.e-12
        for cut in range(5):
            processed=np.arange(4)<cut
            step=r*(cut>=2)+(t*processed)@D.T
            c=(v+step)%4;d=(vp-step)%4
            mix=np.column_stack([D,r])
            flags=np.r_[processed,cut>=2]
            seam=(mix[:,flags]!=0).any(axis=1)&(mix[:,~flags]!=0).any(axis=1)
            c0=c*(~seam);d0=d*(~seam)
            active=mass>0
            lost=active&(pi[key(c)]*pi[key(d)]==0)
            problems+=int(np.count_nonzero(lost))
            n+=int(np.count_nonzero(active))
            num=pi[key(v)]*pi[key(vp)]
            den=pi[key(c0)]*pi[key(d0)]
            assert np.all(den[active]>0)
            ratio=max(ratio,float(np.max(num[active]/den[active])))
            assert np.array_equal(H(d0),H(c0+r-2*r*(cut>=2)+(c-c0)-(d-d0)))
            # Side information and barred profiles determine both full profiles.
            count=np.bincount(256*key(c)+key(d))
            assert np.max(count)==kernel
    assert problems>0
    return dict(nonzero_paths=n,zero_weight_before_repair=problems,max_barred_weight_ratio=ratio)

def marginal(rng,d,r):
    def norm1(a):return float(np.abs(np.linalg.eigvalsh(a)).sum())
    def vectors(n,m):
        a=rng.normal(size=(n,m))+1j*rng.normal(size=(n,m))
        return a/np.linalg.norm(a,axis=0)
    states=vectors(d,r);systems=vectors(3,r);p=rng.random(r);p/=p.sum()
    s=(states*p)@adj(states)
    v=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
    target=v@adj(v);target/=target.trace()
    target=.88*s+.12*target
    joint=np.zeros((3*d,3*d),complex)
    for i in range(r):
        a=np.kron(systems[:,i],states[:,i])
        joint+=p[i]*np.outer(a,a.conj())
    dist=norm1(s-target)
    a,U=np.linalg.eigh(s);keep=a>1e-11
    filt=powm(target,.5)@(U[:,keep]/np.sqrt(a[keep]))@adj(U[:,keep])
    transform=np.kron(np.eye(3),filt)
    residual=target-filt@s@adj(filt)
    assert np.linalg.eigvalsh(residual)[0]>-1.e-11
    assert residual.trace().real<=dist+1.e-12
    after=transform@joint@adj(transform)+np.kron(np.eye(3)/3,residual)
    error=norm1(joint-after)
    assert error<=2*math.sqrt(dist)+dist
    assert np.linalg.norm(np.trace(after.reshape(3,d,3,d),axis1=0,axis2=2)-target)<1.e-12
    return float(error/(2*math.sqrt(dist)+dist))

def interference(delta):
    # Destructive phase interference can collapse distinct bare couplings.
    # Directly synthesize the Pauli jumps in the reviewer example.
    one=np.eye(4)
    x1,z1,x2,z2=[np.kron(A,B) for A,B in [(X,I),(Z,I),(I,X),(I,Z)]]
    y1=np.kron(Y,I);y2=np.kron(I,Y)
    H=delta*(y1+2*y2+.5*y1@y2)
    tau=expm(-H);tau/=tau.trace()
    A=x1;B=y1@x2
    phases=[];jumps=[];resid=0.
    for j,P in enumerate([x1,z1,x2,z2]):
        L=np.zeros_like(H);labels=[];amps=[]
        for a,b in product([-1,1],repeat=2):
            projector=(one+a*y1)@(one+b*y2)/4
            d=-a*(2+b) if j<2 else -b*(4+a)
            labels.append(d)
            amp=np.exp(-delta*d/4)*[1,1j*a,a,1j*a*b][j]
            amps.append(amp)
            L+=amp*P@projector
        assert len(set(labels))==4
        phases.append(float(np.outer(amps,np.conj(amps)).real.min()))
        ideal=powm(tau,.25)@(A if j<2 else B)@powm(tau,-.25)
        resid=max(resid,norm(L-ideal))
        jumps.append(L)
    assert resid<1.e-12 and min(phases)<0 and kms(tau,jumps,np.zeros_like(H))<1.e-12
    for p in [x2,x1@y2]:
        assert not np.any(p@A-A@p) and not np.any(p@B-B@p)
    assert not np.any(x2@x1@y2+x1@y2@x2)
    # Encoding and one final recovery using the gauge spin in the X basis.
    iso=np.vstack([I,I])/np.sqrt(2)
    dec=(one+x1)/2+(one-x1)@x2/2
    E=expm(delta**(-.5)*lindblad(4,jumps,H))
    ch=[]
    for i,j in product([0,1],repeat=2):
        a=np.outer(iso[:,i],iso[:,j])
        out=(E@vec(a)).reshape(4,4,order='F')
        reduced=np.trace((dec@out@dec).reshape(2,2,2,2),axis1=0,axis2=2)
        ch.append(reduced[i,j])
    return dict(delta=delta,time=delta**(-.5),max_jump_error=float(resid),min_real_gram=min(phases),
                Fe=float(sum(ch).real/4))
def main():
    rng=np.random.default_rng(9446)
    reps=[marginal(rng,d,r) for d in [2,3,5,7] for r in [1,d-1,d+2] for _ in range(10)]
    data={'mixtures':[mixture(seed) for seed in range(8712,8717)],'cuts':[cuts(m) for m in [2,3,4,6]],
          'seams':seams(),'marginals':len(reps),'filter_ratio':max(reps),
          'interference':[interference(d) for d in [1.e-1,1.e-2,1.e-3,1.e-4,1.e-6,1.e-8]]}
    assert data['interference'][-1]['Fe']>.99999
    print(data['mixtures'][0],data['cuts'][0],data['seams'],data['interference'][-1])
    (ROOT/'runs'/'bulk.json').write_text(json.dumps(data,indent=2)+'\n')
if __name__=='__main__':main()

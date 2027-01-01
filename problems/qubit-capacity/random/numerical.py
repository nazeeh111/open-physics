"""Independent floating-point checks with the physical Pauli dilation and heat flow.

Run with python3 -B numerical.py and NumPy from this directory.
The all-length proofs and the finite rational checks are separate.
"""
from math import exp, log
import numpy as np

from exact import T, dual, isotropic_spaces, weight

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

RNG = np.random.default_rng(20270101)
PAULIS = np.array([np.eye(2), [[0,1],[1,0]], [[1,0],[0,-1]], [[0,-1j],[1j,0]]])
ADJ = lambda x: x.conj().T
TOL = 2e-9


def near(x,y):
    np.testing.assert_allclose(x,y,rtol=TOL,atol=TOL)


def word_matrix(g,n):
    result = np.array([[1j*0+1]])
    for i in range(n):
        result = np.kron(result, PAULIS[((g>>i)&1)+2*((g>>(i+n))&1)])
    return result


def generators(S):
    terms = {0}
    for v in S:
        if v not in terms:
            yield v
            terms.update(x^v for x in tuple(terms))


def table(n,S):
    """Build all fine cells grouped into syndromes, each entry listing physical errors."""
    Sp = dual(S,n)
    syms = sorted({min(x^v for v in Sp) for x in range(4**n)})
    logical = sorted({min(u^v for v in S) for u in Sp})
    cells = np.array([[[y^l^v for v in S] for l in logical] for y in syms])
    assert np.array_equal(np.sort(cells.reshape(-1)),np.arange(4**n))
    return cells


def pauli_law(n,t):
    wt = np.array([weight(x,n) for x in range(4**n)])
    return ((1+3*t)/4)**(n-wt)*((1-t)/4)**wt


def bell_score(decoder,kraus):
    # Rows of the resulting matrix give the Kraus traces over all trajectories.
    return np.linalg.norm(np.einsum('aij,bji->ab',decoder,kraus))**2/kraus.shape[-1]**2


def matrix_check(n,S,t):
    """Recover all three scores using Kraus matrices on the physical outputs."""
    d = 2**n
    M = d//len(S)
    P = np.stack([word_matrix(g,n) for g in range(d*d)])
    proj = np.eye(d,dtype=complex)
    for g in generators(S):
        proj = proj@(np.eye(d)+RNG.choice([-1,1])*P[g])/2
    near(proj@proj,proj)
    ev,U = np.linalg.eigh(proj)
    assert np.sum(ev>.5)==M
    # Rotate the logical basis by a generic complex unitary.
    V = U[:,ev>.5]@np.linalg.qr(RNG.normal(size=(M,M))+1j*RNG.normal(size=(M,M)))[0]
    p = pauli_law(n,t)
    raw = P@V
    K = np.sqrt(p)[:,None,None]*raw
    Kc = K.transpose(1,0,2)
    C = K.transpose(2,1,0).reshape(M*d,d*d)
    W = C@ADJ(C)/M
    cells = table(n,S)
    mass = p[cells].sum(axis=2)
    near(np.linalg.eigvalsh(W),np.sort(mass.reshape(-1)))
    beta = M*M*mass.min(axis=1).sum()
    FB = mass.max(axis=1).sum()
    FE = np.linalg.norm(np.sqrt(mass).sum(axis=1))**2/(M*M)
    assert -TOL<=beta<=FE+TOL and max(FB,FE)<1+TOL

    # The receiver inverts one logical class per syndrome.
    winners = cells[np.arange(len(mass)),mass.argmax(axis=1),0]
    Db = raw[winners].conj().transpose(0,2,1)
    near(sum(ADJ(D)@D for D in Db),np.eye(d))
    near(bell_score(Db,K),FB)

    # The environment performs a partial isometry from the polar decomposition.
    L,vals,R = np.linalg.svd(C,full_matrices=False)
    assert min(vals)>1e-12
    Dfull = (L@R).conj().reshape(M,d,d*d).transpose(1,0,2)
    near(bell_score(Dfull,Kc),FE)
    # All received environment states are in the initial space of this map.
    near(sum(ADJ(D)@D for D in Dfull)@Kc,Kc)

    # In each syndrome remove exactly the fixed output permitted by its least mass.
    fixed = sum(M*w.min()*(raw[indices[0,0]]@ADJ(raw[indices[0,0]]))
                for w,indices in zip(mass,cells))
    near(np.trace(fixed),beta)
    residual = W-np.kron(np.eye(M)/M,fixed)
    assert np.linalg.eigvalsh(residual)[0]>-TOL
    assert np.linalg.eigvalsh(W-1.001*np.kron(np.eye(M)/M,fixed))[0] < -1e-11
    ev,Vf = np.linalg.eigh(fixed)
    target = np.kron(np.eye(M),Vf*np.sqrt(ev))
    coeff = np.linalg.pinv(C)@target
    near(C@coeff,target)
    near(np.linalg.norm(coeff,2),1)
    Dflag = coeff.T.reshape(M,d,d*d).transpose(1,0,2)
    for i in range(M):
        for j in range(M):
            env = K[:,:,i]@K[:,:,j].conj().T
            recovered = sum(D@env@ADJ(D) for D in Dflag)
            near(recovered,beta*np.outer(np.eye(M)[i],np.eye(M)[j]))
    return FB,FE,beta


def average_rows(S,n):
    idx = np.arange(4**n)
    return idx[:,None]^np.array(S)[None,:]


def flow(n,S,t,t0,sigma,a,L):
    """Compare both derivatives and the integrated estimates for all nested pairs."""
    Sp = dual(S,n)
    G = tuple(range(4**n))
    idx = np.arange(4**n)
    translations = np.array([(x<<i)|(z<<(n+i)) for i in range(n)
                             for x in (0,1) for z in (0,1)])
    neighbors = idx[:,None]^translations[None,:]
    s,s0 = -log(t),-log(t0)
    assert sigma*(s-s0)>0 and 0<2*a<min(1/(64*(1+L)),abs(s-s0)/(5*(1+L)))
    assert 2*log((1+3*max(t,t0))/(1-max(t,t0))) <= L
    for A,B in (((0,),S),(Sp,G),(S,Sp)):
        Ai,Bi = average_rows(A,n),average_rows(B,n)
        def pair(time):
            law = pauli_law(n,exp(-time))
            P = law[Ai].mean(axis=1)
            Q = law[Bi].mean(axis=1)
            return P,np.log(P/Q)

        def Tvalue(time,h):
            P,f = pair(time)
            if not h:
                return sigma*(P@f)
            return np.log1p(P@np.expm1(sigma*h*f))/h

        h = 2*a
        b = sigma*h
        P,f = pair(s)
        Z = np.exp(b*f)
        logmean = np.log1p(P@np.expm1(b*f))
        delta = f[neighbors]-f[:,None]
        near(P@Z,pauli_law(n,t)@Z)
        assert np.max(abs(delta)) <= L+TOL
        cost = (b*np.expm1((1+b)*delta)-(1+b)*np.expm1(b*delta))/b
        change = (np.expm1(b*delta)-b*delta)/h**2
        assert np.min(cost-4*change/(5*(1+L))) >= -TOL
        neg = ((P*Z)@cost.sum(axis=1))/(4*(P@Z))
        order = ((P*Z)@(b*f-logmean))/(h*h*(P@Z))
        assert order <= (P*Z)@change.sum(axis=1)/(P@Z)+1e-8
        assert neg+1e-8 >= order/(5*(1+L))
        dx = 1e-5
        ds = -sigma*(Tvalue(s+dx,h)-Tvalue(s-dx,h))/(2*dx)
        da = (Tvalue(s,h+dx)-Tvalue(s,h-dx))/(2*dx)
        assert abs(neg-ds)<5e-7 and abs(order-da)<5e-7
        assert Tvalue(s,h)<=Tvalue(s0,0)+TOL
    pi = pauli_law(n,t)
    b = pi[average_rows(Sp,n)].sum(axis=1)
    m = pi[average_rows(S,n)].sum(axis=1)
    gap = np.log2(len(S)*b*pi/m)
    assert pi@np.exp2(sigma*a*gap)<=1+TOL
    if len(S)==2**n:
        # The wrong sign contradicts the comparison on every pure stabilizer input.
        assert pi@np.exp2(-sigma*a*gap) > 1+1e-6


def shell_checks(n,S):
    cells = table(n,S)
    pi = pauli_law(n,.82)  # q_1 = .135
    fine = pi[cells].sum(axis=2)
    b = fine.sum(axis=1)
    loggap = np.log2(len(S)*b[:,None,None]*pi[cells]/fine[:,:,None])
    w = np.array([weight(x,n) for x in range(4**n)])
    count = 0
    for shell in range(1,n+1):
        active = w[cells]==shell
        chosen = active.sum(axis=2).argmax(axis=1)
        group = cells[np.arange(len(b)),chosen,:].reshape(-1)
        chosen_errors = group[w[group]==shell]
        if not len(chosen_errors):
            continue
        P = np.zeros_like(pi)
        P[chosen_errors] = 1/len(chosen_errors)

        def entropy(v):
            x = v[v>0]
            return -x@np.log2(x)

        def G(law):
            m = law[cells].sum(axis=2)
            return entropy(law)-entropy(m)+entropy(m.sum(axis=1))-np.log2(len(S))

        near(G(P),np.log2(len(chosen_errors)/len(S)))
        # A generic independent additional noise suffices for monotonicity.
        transfers = np.arange(4**n)[:,None]^chosen_errors[None,:]
        smoothed = pauli_law(n,.84)[transfers].mean(axis=1)
        cross = -(smoothed[cells]*loggap).sum()
        assert G(P)<=G(smoothed)+TOL and G(smoothed)<=cross+TOL
        data = smoothed@np.log2(smoothed/pi)
        assert cross/8192<=data+TOL
        count+=1
    return count


def main():
    num_codes,unit_checks,flow_count,shell_count = 0,0,0,0
    for n in (1,2,3):
        for spaces in isotropic_spaces(n):
            for S in sorted(spaces):
                flow(n,S,float(T),.71,1,1/2048,5)
                # q=.12 lies below q0=.146394, where Lyu-He supplies the sign.
                flow(n,S,.84,1-4*.146394/3,-1,1/4096,7)
                flow_count += 6
            selected = sorted(spaces)
            if len(selected)>8:
                selected = [selected[index] for index in RNG.choice(len(selected),8,replace=False)]
            for S in selected:
                shell_count+=shell_checks(n,S)
                for t in (float(T),.84):
                    matrix_check(n,S,t)
                    num_codes+=1
                    unit_checks+=(2**n//len(S))**2
    FB,FE,beta=matrix_check(2,(0,12),float(T))
    near([FB,FE,beta],[.6466858422222221,.7216156342935854,.3248666666666667])
    print(f"Repetition example: B={FB:.9f}, E={FE:.9f}, flagged={beta:.9f}")
    print(f"{num_codes} physical dilations and {unit_checks} logical matrix-unit tests passed.")
    print(f"{flow_count} heat-flow tests in both directions and {shell_count} shell tests passed.")
    print("Wrong-sign moment and excessive fixed-output controls rejected.")


if __name__=="__main__":
    main()

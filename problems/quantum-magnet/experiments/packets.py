"""Direct finite matrix checks for the packet argument.

Use ./run experiments/packets.py from the project root.
"""
import numpy as np
from scipy import linalg as la
from itertools import product

rng = np.random.default_rng(874452)
kron = np.kron
Id = np.identity
dag = lambda x: x.conj().T
N = 4
R = 2
E = 4


def matrix(m, n=None):
    n = n or m
    return rng.normal(size=(m,n)) + 1j*rng.normal(size=(m,n))


def density(n):
    v=matrix(n)
    x=v@dag(v)+.02*Id(n)
    return x/np.trace(x).real


def unitary(n):
    return la.qr(matrix(n))[0]


def psd_power(x,p):
    u,v=la.eigh(x)
    return (v*u**p)@dag(v)


def project(v):
    return np.outer(v,v.conj())


def reduced(x,l,r,right=False):
    return np.einsum("abac->bc" if right else "abcb->ac",x.reshape(l,r,l,r))


def hs2(x):
    return float(np.vdot(x,x).real)


def dist(x):
    return np.abs(la.eigvalsh((x+dag(x))/2)).sum()


errors=[]
test=[]
for trial in range(20):
    joint=density(N*R)
    env=reduced(joint,N,R,True)
    thermal=density(N)
    sigma=kron(thermal,env)
    p,U=la.eigh(joint)
    q,V=la.eigh(sigma)
    theta=np.log(p[:,None])-np.log(q[None,:])
    mat=dag(U)@V
    D=np.sum(p[:,None]*np.abs(mat)**2*theta)
    def packet(y):
        return U@(np.exp(theta/2-.5*(y-theta)**2)*np.pi**(-.25)*mat)@dag(V)
    grid=np.linspace(theta.min()-9,theta.max()+9,601)
    dy=grid[1]-grid[0]
    values=np.array([packet(y) for y in grid])
    out=values@sigma@values.conj().transpose(0,2,1)
    errors.append(la.norm(joint-dy*out.sum(axis=0)))
    for y0 in [1,2,4,8,16,24]:
        remainder=dy*np.trace(out[grid>y0],axis1=1,axis2=2).real.sum()
        assert remainder <= (D+2)/y0+1e-11
    scaled=np.exp(-grid[:,None,None]/2)*values
    assert la.svdvals(scaled.reshape(-1,8))[0]>0
    norms=np.linalg.svd(scaled,compute_uv=False)[:,0]
    assert norms.max()<=np.pi**(-.25)*np.exp(.125)+1e-12
    iop=kron(unitary(N),Id(R))
    gcost=dy*hs2((iop@values-values@iop)@psd_power(sigma,.5))
    vs=np.linspace(-10,10,601)
    mats=np.array([psd_power(joint,.5+1j*v)@psd_power(sigma,-.5-1j*v) for v in vs])
    scaled=(iop@mats-mats@iop)@psd_power(sigma,.5)
    direct=(vs[1]-vs[0])*hs2(np.exp(-vs[:,None,None]**2/2)*np.pi**(-.25)*scaled)
    errors.append(abs(gcost-direct))
    # Pure columns on SE for a deliberately correlated discarded system.
    us=[unitary(E*N) for _ in range(3)]
    weights=rng.dirichlet(np.ones(len(us)))
    trial_state=sum(weight*reduced(project(u[:,0]),E,N,True) for weight,u in zip(weights,us))
    vals=la.eigvalsh(trial_state,thermal)
    alpha,beta=vals[0],vals[-1]
    trial_joint=kron(trial_state,env)
    def dual_basis(i):
        count=0
        for j in range(2):
            for k in range(2):
                z=np.zeros((2,2))
                z[j,k]=1
                yield kron(z,Id(2)) if i==0 else kron(Id(2),z)
    zeta=np.zeros_like(joint)
    sep=np.zeros_like(joint)
    mass=0
    leak=0
    sumcost=0
    energy=0
    # Complete degree-two product matrix units on the physical spins.
    for i,j in product(range(N),repeat=2):
        L=np.zeros((N,N))
        L[i,j]=1
        L=kron(L,Id(R))
        energy+=dy*hs2((L@values-values@L)@psd_power(trial_joint,.5))
    sel=np.arange(0,len(grid),10)
    # Overall statistics from matrix multiplication, with sparse subgrid for branch checks.
    zeta=dy*(values@trial_joint@values.conj().transpose(0,2,1)).sum(axis=0)
    assert la.eigvalsh(zeta-alpha*joint).min()>-1e-10
    assert la.eigvalsh(beta*joint-zeta).min()>-1e-10
    zeta_test=np.zeros_like(joint)
    for weight,u in zip(weights,us):
        v=u[:,0]
        pz=kron(project(v),Id(R))
        qs=[]
        for j in [0,1]:
            proj=np.diag([int((n>>(2*(1-j)))&3==0) for n in range(4*4)])
            qs.append(kron(u@proj@dag(u),Id(R)))
        seed=kron(v[:,None],psd_power(env,.5))
        for k in sel:
            amp=kron(Id(E),values[k])@seed
            A=amp@dag(amp)
            delta=10*dy*weight
            zeta_test+=delta*reduced(A,E,N*R,True)
            leak+=delta*hs2(amp-pz@amp)
            sumcost+=delta*sum(hs2(amp-Q@amp) for Q in qs)
            mass+=delta*hs2(amp)
            coeff=dag(kron(u,Id(R)))@amp
            for h in range(N*E):
                B=coeff[h*R:(h+1)*R]
                sep+=delta*kron(reduced(project(u[:,h]),E,N,True), B@dag(B))
    errors.append(la.norm(zeta-zeta_test))
    errors.append(la.norm(reduced(zeta_test-sep,N,R,True)))
    assert leak<=sumcost+1e-10 and sumcost <= 2*16*energy
    assert la.eigvalsh(sep.reshape(N,R,N,R).transpose(0,3,2,1).reshape(N*R,N*R)).min()>-1e-11
    assert dist(zeta_test-sep)<=4*np.sqrt(mass*leak)+1e-10
    test.append([alpha,beta,leak/sumcost,sumcost/energy,dist(zeta_test-sep)/(4*np.sqrt(mass*leak))])

print('20 direct checks', 'max identity residual',max(errors))
print('min, max order ratios, leakage, total cost, trace cost')
print(np.array(test).min(axis=0))
print(np.array(test).max(axis=0))
assert max(errors)<2e-10
# Propagation example by direct products with no periodic wrap.
X=np.array([[0.,1.],[1.,0.]])
Y=np.array([[0.,-1j],[1j,0.]])
Z=np.diag([1.,-1.])
from functools import reduce
def site_ops(n, m):
    return reduce(np.kron,[m.get(i,Id(2)) for i in range(n)])
for n in range(1,7):
    L=n+1
    K=sum(site_ops(L,{i:X,i+1:Z}) for i in range(n))
    B=site_ops(L,{n:X})
    A=site_ops(L,{0:Z})
    for j in range(n):
        assert not np.any(A@B-B@A)
        A=K@A-A@K
    signal=site_ops(L,{**{i:Y for i in range(n)},n:Z})*(-2j)**n
    assert np.array_equal(A@B-B@A,signal@B-B@signal)
print('Nested commutator front through six bonds passed.')

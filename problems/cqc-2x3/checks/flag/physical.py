"""Independent matrix checks in double precision. No sign proof uses these."""
from math import log
import numpy as np

I2,I3 = np.eye(2),np.eye(3)
X = np.array([[0,1],[1,0]],complex)
Y = np.array([[0,-1j],[1j,0]])
Z = np.diag([1,-1])
R = np.fft.ifft(I3, norm='ortho')


def dag(x):
    return x.conj().T


def ck(b, msg):
    if not b:
        raise ValueError(msg)


def S(r):
    p = np.linalg.eigvalsh(r)
    ck(min(p)>-1e-11, "indefinite state")
    q = p[p>1e-13]
    return -sum(q*np.log2(q))


def bits(p):
    q = p[p>1e-14]
    return -sum(q*np.log2(q))


def partial(r):
    n,m = 2,r.shape[0]//2
    s = r.reshape(n,m,n,m)
    return np.trace(s,axis1=1,axis2=3),np.trace(s,axis1=0,axis2=2)


def info(r):
    return sum(S(a) for a in partial(r))-S(r)


def table(r,axis,F):
    out = [[np.trace(r@np.kron((I2+j*axis)/2, np.outer(a,a.conj()))).real
            for a in F.T] for j in [1,-1]]
    p = np.array(out)
    ck(p.min()>-1e-13 and abs(p.sum()-1)<1e-12,'table')
    return p,bits(p.sum(1))+bits(p.sum(0))-bits(p.ravel())


def alpha(x,y,z):
    return (I2+x*X+y*Y+z*Z)/2


def example():
    e,u,v = I3
    w = (4+3j)/5
    b,f = (4*u+3*w*v)/5,(3*u-4*w*v)/5
    frame = np.stack([e,b,f],axis=1)
    ck(np.allclose(dag(frame)@frame,I3,atol=1e-14),'frame')
    A = np.kron(I2,frame[:,:2])
    a = alpha(.4,0,.2)
    h = np.kron(a,np.diag([1/3,2/3])) + (np.kron(X,Y)+np.kron(Z,Z))/50
    rho = A@h@dag(A)
    print('plane eigenvalues',np.linalg.eigvalsh(h),'quantum',info(rho))
    l = np.outer(f,f.conj())
    for ax,M,expect in [(Z,I3,0),(X,R,29/189)]:
        r = table(rho,ax,M)[0].sum(0)
        s = np.diag(dag(M)@l@M).real
        ck(abs(min(s/r)-expect)<1.e-13,'minimum')
        print('column laws',r,s)
    for y,coh,rank in [(0,0,6),(np.sqrt(.6),0,5),(0,2**-21,6)]:
        state = .4*rho+.6*np.kron(alpha(.2,y,.6),l)
        state += coh*np.kron(X,np.outer(e,f.conj())+np.outer(f,e))
        al,bt = partial(state)
        ev = np.linalg.eigvalsh(state)
        ck(abs(np.trace(state)-1)<1.e-14 and np.allclose(state,dag(state)), 'state')
        ck(min(ev)>-1.e-15 and (ev>1.e-12).sum()==rank, 'rank')
        ck(max(abs(np.linalg.eigvalsh(bt)-np.array([2,4,9])/15))<1.e-14,'spectrum')
        ck(np.linalg.norm(al-alpha(.28,.6*y,.44))<1.e-14,'marginal')
        M = table(state,Z,I3)[1]+table(state,X,R)[1]
        print('rank',rank,'coherence',coh,'total',info(state),'measured',M,'gap',info(state)-M)
        ck(info(state)-M>1/2.e5/log(2),'coherence lower bound')


def mixing():
    def state(n,r):
        m = rng.normal(size=(n,r))+1j*rng.normal(size=(n,r))
        m = m@dag(m)
        return m/np.trace(m).real
    rng = np.random.default_rng(98436)
    worst = float('inf')
    for j in range(144):
        p = [.4,.005,.99,.82][j%4]
        c = [0,1,.131,.68][(j//4)%4]
        d = (j//16)%3+2
        r = state(2*d,j%(2*d)+1)
        a,b = partial(r)
        phi = state(2,1+j%2)
        s = c*b+(1-c)*state(d,1+(j//4)%d)
        mix = p*r+(1-p)*np.kron(phi,s)
        w = log(p+(1-p)*c)/log(p)
        h = S(p*a+(1-p)*phi)-p*S(a)-(1-p)*S(phi)
        worst = min(worst,p*info(r)+w*h-info(mix))
    ck(worst>=-1.e-11,'binary mixing')
    for p in [.18,.5,.96]:
        for c in [0.,.121,.5,1.]:
            m = p+(1-p)*c
            def h(e):
                return -e*np.log(e)-(1-e)*np.log1p(-e)
            e = 1.e-8
            test = (h(p*e)-m*h(p*e/m))/(h(p*e)-p*h(e))
            ck(abs(test-log(m)/log(p))<2e-7,'sharp family')
    print('144 quantum mixtures and 12 rare-event limits checked')


def geometry():
    # Direct compression, with random rays and near the exceptional alignment.
    rng = np.random.default_rng(3211)
    for j in range(360):
        f = rng.normal(size=3)+1j*rng.normal(size=3)
        if j%2:
            f = f*10.**(-(j%13)) + [0,1,-1]
        f /= np.linalg.norm(f)
        s,t = abs(f[0])**2,abs(np.vdot(f,R[:,0]))**2
        h = [1.e-4,.23,1.,3.12,328][j%5]
        k,r = 3/(3+h),h/(1+h)
        D = np.diag([k,0,0])+r*np.outer(R[:,0],R[:,0].conj())
        P = I3-np.outer(f,f.conj())
        u = max(np.linalg.eigvalsh(P@D@P))
        ck(u<=1-k/(1+h)*(np.sqrt(s)-h*np.sqrt(t/3))**2+1.e-13,'compression')
    print('360 independent compression comparisons passed')


if __name__ == '__main__':
    np.set_printoptions(precision=12)
    example()
    mixing()
    geometry()

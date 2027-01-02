"""Exact arithmetic for the finite point, followed by independent matrix tests with --matrix.

Run python3 -B experiments/overlap.py for the rational inequalities.
Run ./run experiments/overlap.py --matrix for the full channel checks.
"""
from fractions import Fraction as F
from itertools import product
import math
import sys


def upper_exp_minus(z):
    """Return (sum_{k=0}^80 z^k / k!)^-1 using exact arithmetic."""
    assert z >= 0
    y = F(1)
    for k in reversed(range(1, 81)):
        y = 1 + F(z)*y/k
    return 1/y


def exact_bounds():
    b, t, eta = 48, 40, F(1, 20)
    a0, p, u = 1-eta, F(".999835"), F(".01285")
    assert ((p-F(1,2))*(1+a0))**2 < a0 and 1-p < u**2
    for n, *bounds in ((2, ".18965", ".726", ".0961", ".9685"),
                       (3, ".22493", ".598", ".0486", ".9914")):
        g, c, loss, goal = map(F, bounds)
        d2 = 1+(n-1)*a0**2
        assert (1+n*g)**2 < d2 and c*c*d2 > 1
        r = F(".53")
        assert min(a0, 1-3*eta/2)**2 > n*r**2
        S = 2*n*(1+c)*upper_exp_minus(b*g) + 12*upper_exp_minus(b*r)
        assert 12*S < loss**2
        z = S*t/2
        amp = p*(1-z+z*z/2-z**3/6) - (1-p)*upper_exp_minus(3*t) \
            - loss*(t*upper_exp_minus(b*r)+u/3)
        assert amp > 0 and amp**2 > goal
        print(f"rational compass n={n} lower {float(amp**2):.10f} > {float(goal)}")
    s, a, m, q = F(1,3), eta/6, F(".000000113"), F(".000000251")
    assert upper_exp_minus(b*s) < m and upper_exp_minus(b*(s-2*a)) < q
    lam = 8/(3*(1+q))
    root = F(".001064")
    assert 2*upper_exp_minus(lam*t)+12*q/lam < root**2
    delta, r0, dr, c = F(1,40000), 50, F(".16"), F(7,6)
    assert delta == F(1,1000*t) and delta <= a
    assert 2*1000*3*a >= r0 and 2*F('3.2')/t <= dr and 3*c*c > 4
    du, dv, dc = 4*b*q*delta, b*delta, c*(b*q+2/a)*delta
    dt = upper_exp_minus(3*t)
    M = (1+dt)/r0
    B0 = t*du/3 + dv/9
    B1 = (t*du+t*dt*(dv+dr))/r0+(1+dt)*(du+dv+dr)/(r0*r0)
    err, variation = 8*m*t/3, max(t*du, c*(B0+B1)+dc*M)/4
    assert err < F(".000013") and variation < F(".00010")
    result = F(1,2)+root+err+variation
    assert result < F(".5012") and 1-12*q*t > F(".99987")
    print(f"rational exchange upper {float(result):.10f} < 0.5012")
    print(f"rational calibrated lower {float(1-12*q*t):.10f} > 0.99987")


def matrix_tests():
    """Check the exchange reduction on all 256 operators and evaluate full channels."""
    import numpy as np
    from scipy.linalg import eigh, expm, eigvalsh
    from scipy.special import expit
    import compass as cp
    I = np.eye(16)
    op = lambda u,v: np.outer(u,v.conj())
    omega, b0, t0, a = 1000*math.pi, 48, 40, 1/120
    vec = lambda m: m.reshape(-1)
    residuals, perturbations, counterterms = {}, [], []

    def check(key, x, tol=1e-9):
        value = np.max(np.abs(x))
        assert value < tol, (key, value)
        residuals[key] = max(residuals.get(key, 0.),float(value))

    def generator(H, b, ell, clock):
        E, U = eigh(H)
        gaps = E[:,None]-E[None,:]
        d = gaps.ravel()
        c = np.cosh(.5*b*d)
        K = np.exp(-.5*(ell*(d[:,None]-d))**2)
        if clock:
            K *= 2*np.sqrt(c[:,None]*c)/(c[:,None]+c)
        rates = expit(-b*d)
        C = K*np.sqrt(rates[:,None]*rates)
        check("kernel diag",np.diag(C)-rates)
        if clock:
            Cminus = K*np.sqrt(expit(b*d[:,None])*expit(b*d))
        gain = np.zeros((256,256),complex)
        for A in cp.LOCAL:
            W = U.conj().T @ A @ U
            Z = op(vec(W),vec(W))
            coeff = Z*C
            gain += coeff.reshape(16,16,16,16).transpose(0,2,1,3).reshape(256,256)
            if clock:
                eff = lambda c: np.einsum('ijil->lj',c.reshape(16,16,16,16))
                check("clock complement",eff(coeff)+eff(Z*Cminus)-I)
                assert eigvalsh(eff(coeff))[-1] < 1+1e-10
        B = (vec(I) @ gain).reshape(16,16).T
        Hd = .5j*np.tanh(b*gaps/4)*B
        D = -1j*(omega*np.diag(E)+Hd)-B/2
        L = gain + np.kron(D,I)+np.kron(I,D.conj())
        tau = np.exp(-b*(E-E[0]))
        tau = np.diag(tau/tau.sum())
        check("Gibbs",L @ vec(tau))
        check("trace",vec(I) @ L)
        check("Hermitian drift",Hd-Hd.conj().T)
        check("no jump",D+1j*omega*np.diag(E)+expit(-b*gaps/2)*B)
        counterterms.append(np.linalg.norm(Hd@tau-tau@Hd))
        return E,U,L,D,B

    sing = np.array([0,1,-1,0])/np.sqrt(2)
    tr = [np.kron(A,np.eye(2)) @ sing for A in (cp.X,cp.Y,cp.Z)]
    S0 = np.kron(sing,sing)
    S1 = sum(np.kron(v,v) for v in tr)/np.sqrt(3)
    Z = op(S0,S1)
    W = sum(op(np.kron(sing,v),np.kron(v,sing)) for v in tr)
    nominal = cp.exchange()
    R = 3*nominal - 1.5*nominal@(nominal-I/3)
    check("spin observable",eigvalsh(R)-np.repeat([0,1,2],[2,9,5]))
    s = 1/3

    def exchange(theta,b,ell,clock,dense=False):
        E,U,L,D,B = generator(cp.exchange(theta),b,ell,clock)
        check("exchange commutator",(E[:,None]-E[None,:])*B)
        h=lambda d: expit(-b*d)
        alpha = 2*h(-s)/np.sqrt(3)
        gamma = 2/np.sqrt(3)*np.sqrt(h(-s+theta)*h(-s-theta))*np.exp(-2*(ell*theta)**2)
        if clock:
            gamma *= np.sqrt(1-(np.tanh(b*s/2)*np.tanh(b*theta/2))**2)
        u = 3*h(s-theta)+8*h(s)+h(s+theta)
        v = 4*h(-s)/3+h(-s+theta)+h(-s-theta)/3+2.5+h(-theta)+5*(h(2*s-theta)+h(2*s))/3
        row=lambda M: vec(U.conj().T@M@U).conj()
        z,w,zb,wb = map(row,(Z,W,Z.conj().T,W.conj().T))
        check("singlet derivative",z@L+(u+1j*omega*theta)*z-alpha*w-gamma*wb)
        check("triplet derivative",w@L+(v+1j*omega*theta)*w-3*np.exp(-b*s)*(alpha*z+gamma*zb))
        q = np.exp(-b*(s-2*a))
        A = row(R) @ L+8*row(R)/(3*(1+q))-12*q*vec(I)
        assert eigvalsh(A.reshape(16,16))[-1] < 1e-9
        if dense:
            assert gamma>1
            perturbations.append(gamma)
            Q = np.kron(U,U.conj())
            return Q@expm(t0*L)@Q.conj().T

    def companion(n,factors,b,ell,clock,dense=False):
        H=cp.compass(n,factors)
        E,U,L,D,B = generator(H,b,ell,clock)
        ground = U[:,:2]
        p = np.mean(factors,axis=1)
        r = np.linalg.norm(p)
        d = np.diff(factors,axis=1).ravel()/2
        check("ground",E[:2]+r/n)
        for k,axis in enumerate([0,2] if n==2 else [0,1,2]):
            wk = np.sqrt(p[k]**2+d@d-d[k]**2)
            block = U[:,np.abs(E+wk/n)<1e-9]
            Y = [block.conj().T @ A @ ground for A in cp.SIGMA[:,axis]]
            check("target effect",sum(y.conj().T@y for y in Y)-2*(1+p[k]**2/(r*wk))*np.eye(2))
        if dense:
            V = U.conj().T @ eigh(cp.compass(n))[1][:,:2]
            amp = np.trace(V.conj().T@expm(t0*D)@V)/2
            fidelity = abs(amp)**2
            assert fidelity > (.9685 if n==2 else .9914)
            output = cp.state(expm(t0*L),cp.bell(V))
            bell_weight = np.trace(output@cp.bell(V)).real
            assert bell_weight >= fidelity-2e-9
            print(f"clock={clock} n={n} no-jump {fidelity:.9f} accepted Bell {bell_weight:.9f}")

    def limiting_returns(H, need, exit_weight):
        """Zero-temperature, all frequencies in one jump per Hadamard row."""
        e, U = eigh(H)
        g = e[2]-e[0]
        assert g > 0.1 and abs(e[0]-e[1]) < 1e-11
        gaps = e[:,None]-e[None,:]
        mask = (gaps < -1e-10) + (abs(gaps) < 1e-10)/np.sqrt(2)
        rows = np.array([[1,x,y,x*y] for x,y in product([1,-1], repeat=2)])/2
        T = np.einsum('ij,jakl->iakl',rows,cp.SIGMA).reshape(12,16,16)
        energy = U.conj().T @ T @ U
        jumps = energy*mask
        to_ground = jumps[:,:2,:]
        assert np.max(np.linalg.svd(to_ground, compute_uv=False)[:,1]) < 1e-10
        size = lambda v: sum(l.conj().T @ l for l in v)
        B = size(jumps)
        M = size(to_ground)
        assert int(np.sum(eigvalsh(M)>1e-10)) == need
        both = M+sum(l.conj().T@M@l for l in jumps)
        check("zero-T ground effect",B[:,:2])
        assert eigvalsh(B)[2] > 1e-3 and eigvalsh(both)[2] > 1e-3
        ex = (energy * (abs(gaps-g)<1e-10))[:,:,:2]
        assert eigvalsh(size(ex))[0] > exit_weight-1e-10

    limiting_returns(nominal,9,12)
    for n in (2,3):
        for eta in (0, .05, .25):
            f = np.vstack((np.ones((1,2)), np.full((n-1,2),1-eta)))
            limiting_returns(cp.compass(n,f),12,2*(1+1/np.sqrt(1+(n-1)*(1-eta)**2)))
    for clock in (False,True):
        for ell,b in [(0.,3.),(1.,48.),(20.,17.),(75.,48.)]:
            for x in (a,a+1/40000,1.99*a):
                exchange(x,b,ell,clock)
            for n in (2,3):
                f=np.array([[.95001,.967],[.996,.981],[.952,.955]])[:n,:]
                companion(n,f,b,ell,clock)
        for n in (2,3):
            f=np.vstack((np.ones((1,2)),np.full((n-1,2),.95)))
            companion(n,f,b0,1.,clock,True)
            f=np.full((n,2),.95)
            companion(n,f,b0,1.,clock,True)
        pair = [exchange(x,b0,1.,clock,True) for x in (a,a+1/40000)]
        bound=cp.ppt_bound((pair[0]+pair[1])/2)
        assert bound < .5012
        print(f"clock={clock} full mean-channel PPT upper {bound:.9f}")
    assert max(counterterms) > 1e-6 and min(perturbations)>1
    print("maximum residuals",residuals)
    print("Gibbs error omitting drift",float(max(counterterms)))
    print("exchange interference coefficients",list(map(float,perturbations)))


if __name__ == "__main__":
    exact_bounds()
    if "--matrix" in sys.argv:
        matrix_tests()

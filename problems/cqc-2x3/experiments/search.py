#!/usr/bin/env python3
"""Exploratory CQC search. No numerical sign from this file is a proof.

A state is represented by a complex 2d by k factor W. The corresponding
density matrix is WW*/tr(WW*). Final entropies use squared singular values.
Run without options for the controls or with --trials for local optimization.
"""
import argparse
import json
from pathlib import Path
import numpy as np
from scipy.optimize import minimize

LN2 = np.log(2.)
X = np.array([[0.,1.],[1.,0.]])
Y = np.array([[0.,-1j],[1j,0.]])
Z = np.diag([1.,-1.])
H = np.array([[1.,1.],[1.,-1.]])/np.sqrt(2.)


def fourier(d):
    return np.fft.ifft(np.eye(d),norm='ortho')


def outer(z):
    return np.outer(z,z.conj())


def check(test, message):
    if not test:
        raise ValueError(message)


def factor(rho, rank):
    val,u = np.linalg.eigh(rho)
    check(val.min()>-4e-14,'initial state has a negative eigenvalue')
    check(np.abs(val[:-rank]).sum()<1e-12,'rank bound')
    return np.ascontiguousarray(u[:,-rank:]*np.sqrt(val[-rank:].clip(0)),complex)


def entropy(p):
    t=p[p>0]
    return -np.dot(t,np.log(t))


def spectral(w):
    return entropy(np.linalg.svd(w,compute_uv=False)**2)


def table_information(p):
    return entropy(p.sum(0))+entropy(p.sum(1))-entropy(p.ravel())


def measured(w):
    d = len(w)//2
    z = (abs(w)**2).sum(1).reshape(2,d)
    x = (abs(np.kron(H,fourier(d)).conj().T@w)**2).sum(1).reshape(2,d)
    return z,x


def diagnostics(w):
    w = w/np.linalg.norm(w)
    d,k = len(w)//2,w.shape[1]
    z,x = measured(w)
    iz,ix = table_information(z),table_information(x)
    sa = spectral(w.reshape(2,d*k))
    sb = spectral(w.reshape(2,d,k).transpose(1,0,2).reshape(d,2*k))
    sab = spectral(w)
    gap = sa+sb-sab-iz-ix
    rho = w@w.conj().T
    check(np.allclose(rho,rho.conj().T,atol=1e-13,rtol=0),'Hermiticity')
    check(abs(np.trace(rho)-1)<5e-14,'trace')
    check(min(np.linalg.eigvalsh(rho))>-1e-13,'positive semidefinite')
    check(min(z.min(),x.min())>=0 and max(abs(z.sum()-1),abs(x.sum()-1))<1e-13,
          'measurement normalization')
    return dict(factor_columns=k, rank_at_1e_10=int(np.linalg.matrix_rank(w,tol=1e-10)),
                S_A_bits=sa/LN2,S_B_bits=sb/LN2,S_AB_bits=sab/LN2,
                I_ZQ_bits=iz/LN2,I_XR_bits=ix/LN2,I_AB_bits=(sa+sb-sab)/LN2,
                gap_bits=gap/LN2)


def path(eps):
    p = np.array([1.,0.,0.])
    q = np.ones(3)/np.sqrt(3.)
    v = np.array([0.,1.,-1.])/np.sqrt(2.)
    plane = np.eye(3)-outer(v)
    U,V = outer(q)-plane/2,outer(p)-plane/2
    K = 1j*(V@U-U@V)
    return (np.kron(np.eye(2),plane)+eps*(np.kron(X,U)+np.kron(Z,V))
            +eps**2*np.kron(Y,K)/2)/4


def obstruction():
    p = np.array([1.,0.,0.])
    q = np.ones(3)/np.sqrt(3.)
    v = np.array([0.,1.,-1.])/np.sqrt(2.)
    plane = np.eye(3)-outer(v)
    return (np.kron(np.eye(2),plane)+.4*(np.kron(X,outer(q))+np.kron(Z,outer(p))))/4


def four_dimensional():
    a,b=.99440008,.04285957
    p,q=np.array([1.,0.,1.,0.])/np.sqrt(2.),np.array([0.,1.,0.,-1.])/np.sqrt(2.)
    return (np.kron(np.eye(2)+a*X+b*Z,outer(p))+
            np.kron(np.eye(2)+b*X+a*Z,outer(q)))/4


def planes():
    a,b=(np.eye(2)+.5*X+.2*Z)/2,(np.eye(2)+.2*X+.6*Z+.1*Y)/2
    p,q=np.diag([.6,.3,.1]),np.array([[.2,.1j,.1],[-.1j,.4,0.],[.1,0.,.4]])
    mixed=.45*np.kron(a,p)+.55*np.kron(b,q)
    return [('product',np.kron(a,q),6),('two_mixed_products',mixed,6),
            ('missing_qutrit_outcome',np.kron(a,np.diag([.7,.3,0.])),4),
            ('crossed_obstruction',obstruction(),4),
            ('small_correlations',path(.1),4),
            ('dimension_four_positive_excess',four_dimensional(),4)]


def logmat(a):
    values,u = np.linalg.eigh(a)
    # A floor here regularizes the optimizer only, never the entropy checks.
    return (u*np.log(values.clip(1.e-18)))@u.conj().T


def table_term(p):
    v = p.clip(1.e-20)
    h = np.log(v)-np.log(v.sum(0))-np.log(v.sum(1))[:,None]
    return float((p*h).sum()),h.ravel()


def loss(y,targets):
    w = y.view(complex).reshape(6,-1)
    norm = y@y
    rho = w@w.conj().T/norm
    p = rho.reshape(2,3,2,3)
    alpha,tau = p.trace(axis1=1,axis2=3),p.trace(axis1=0,axis2=2)
    grad = logmat(rho)-np.kron(logmat(alpha),np.eye(3))-np.kron(np.eye(2),logmat(tau))
    value = np.vdot(grad,rho).real
    V = np.kron(H,fourier(3))
    for k,(prob,goal) in enumerate(zip(measured(w/np.sqrt(norm)),targets)):
        info,g = table_term(prob)
        G = (V*g)@V.conj().T if k else np.diag(g)
        # The penalty discourages convergence to an information axis.
        short = max(goal-info,0.)
        value += -info+2*short**2/goal
        grad = grad-(1+4*short/goal)*G
    scale = np.sqrt(targets[0]*targets[1])
    grad = grad-np.vdot(grad,rho).real*np.eye(6)
    return value/scale,np.ascontiguousarray(2*grad@w/(norm*scale)).view(float).ravel()


def random_array(rng,shape):
    return rng.normal(size=shape)+1j*rng.normal(size=shape)


def initial(rng,j,k):
    w=random_array(rng,(6,k))
    if j%5==1:
        # One almost pure qubit marginal and a strongly biased qutrit.
        w[:3] *= 20
        w[[0,3]] *= 10
    elif j%5==2:
        # Two distinct products with small, generally entangling perturbations.
        p=rng.random()
        w*=.02
        for i,c in enumerate([p,1-p]):
            w[:,i]+=np.sqrt(c)*np.kron(random_array(rng,2),random_array(rng,3))
    elif j%5==3:
        # Two nearly resolved singletons in the span of opposite-basis rays.
        r=obstruction() if rng.random()>.5 else path(rng.uniform(.05,.8))
        block=factor(r,4)
        w*=rng.choice([1.e-4,.01,.05])
        w[:,:min(4,k)]+=block[:,-min(4,k):]
    elif j%5==4:
        # Approach a qubit-classical equality with an unused output.
        w*=.02
        diagonals=np.array([.56,.08,0.,.14,.22,0.])**.5
        for i in [0,1,3,4]:
            w[i,i%k]+=diagonals[i]
    return np.ascontiguousarray(w/np.linalg.norm(w),complex)


def controls():
    for u in (H,fourier(3),fourier(4)):
        d=len(u)
        check(np.max(abs(u.conj().T@u-np.eye(d)))<1e-13,'unitarity')
        check(np.max(abs(abs(u)**2-1/d))<1e-13,'unbiasedness')
    records={name:diagnostics(factor(r,k)) for name,r,k in planes()}
    check(abs(records['product']['gap_bits'])<1e-12,'product')
    check(records['two_mixed_products']['gap_bits']>0,'mixed inputs')
    check(abs(records['missing_qutrit_outcome']['gap_bits'])<1e-12,'zero outcome')
    check(.0011856 < records['crossed_obstruction']['gap_bits']*LN2 < .0011857,
          'rank-four obstruction')
    check(abs(records['dimension_four_positive_excess']['gap_bits']+.02336234069317)<2e-13,
          'dimension-four sign control')
    r=records['small_correlations']
    ratio=r['gap_bits']/(LN2*r['I_ZQ_bits']*r['I_XR_bits'])
    check(2/27<ratio<.075,'local path')
    rng=np.random.default_rng(6001)
    z=initial(rng,0,6).view(float).ravel()
    h=rng.standard_normal(len(z))
    h/=np.linalg.norm(h)
    targets=(.02,.035)
    fd=(loss(z+1.e-6*h,targets)[0]-loss(z-1.e-6*h,targets)[0])/(2.e-6)
    check(abs(fd-loss(z,targets)[1]@h)<2.e-6,'directional derivative')
    return records


def search(count,seed,maxiter):
    rng=np.random.default_rng(seed)
    records=[]
    for i in range(count):
        k=2+i%5
        w=initial(rng,i//5,k)
        goals=10.**rng.uniform(-4,-.65,size=2)
        res=minimize(loss,w.view(float).ravel(),args=(goals,),method='L-BFGS-B',
                     jac=True,options={'maxiter':maxiter,'ftol':2e-14,'gtol':1e-10})
        u=res.x.view(complex).reshape(6,k)
        out=diagnostics(u)
        out.update(trial=i,iterations=int(res.nit),optimizer_success=bool(res.success),
                   targets_nats=goals.tolist())
        records.append(out)
        if out['gap_bits']< -1e-10:
            out.update(candidate_factor=np.stack((u.real,u.imag),axis=-1).tolist())
            print('Recheck a negative candidate independently at high precision',i,flush=True)
    return records


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--trials',type=int,default=0)
    parser.add_argument('--seed',type=int,default=310317)
    parser.add_argument('--maxiter',type=int,default=250)
    parser.add_argument('--output',type=Path)
    a=parser.parse_args()
    report=dict(controls=controls(),seed=a.seed,maxiter=a.maxiter,
                trials=search(a.trials,a.seed,a.maxiter))
    if a.output:
        a.output.write_text(json.dumps(report,indent=2,allow_nan=False)+'\n')
    for name,control in report['controls'].items():
        print(name, 'gap (bits)',format(control['gap_bits'],'.12g'))
    for k in range(2,7):
        group=[x for x in report['trials'] if x['factor_columns']==k]
        if group:
            print(k,'columns',len(group),'trials, lowest final gap (bits)',
                  format(min(x['gap_bits'] for x in group),'.12g'),
                  'candidates',sum('candidate_factor' in x for x in group))


if __name__=='__main__':
    main()

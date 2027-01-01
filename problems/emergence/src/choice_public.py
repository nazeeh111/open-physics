"""Pilot decision API. Inputs are scalar public measurements only, with no teacher argument."""
import numpy as np
from scipy.special import expit
from choice_law import regression

def statistics(f,lam,R,X,Y):
    """Compressed binary experiments. The order is pooled first view, half first, half second.
    X stores target projections in the pilot directions. A view with no source gives
    conditional likelihood one relative to fair labels. Sum over held-out target probes.
    """
    X=np.asarray(X);R=np.asarray(R);Y=np.asarray(Y)
    assert X.shape[-2]==3 and X.shape[:-1]==R.shape and Y.shape==X.shape[:-2]+(X.shape[-1],)
    assert (R>0).all() and (R<1).all() and np.all(abs(Y)==1)
    z=lam*regression(X,R[...,None],f)
    return np.log1p(z*Y[...,None,:]).sum(axis=-1)

def choose(stats):
    s=np.asarray(stats)
    assert s.shape[-1]==3 and np.isfinite(s).all()
    logit=np.stack([s[...,0],s[...,1]-s[...,2]],axis=-1)
    prob=expit(logit)
    picked=(logit<0).astype(np.int64)
    return picked,prob,np.maximum(prob,1.-prob)

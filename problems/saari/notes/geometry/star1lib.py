"""Shared Fourier-coefficient operations for the full-rank star checks."""
import sympy as sy
from star0 import clean,expand
I=sy.Integer
def subvars(vs,rep):
    if isinstance(vs,list): return [subvars(v,rep) for v in vs]
    return clean(vs.subs(rep,simultaneous=True))
def powf(base,N,a):
    # Coefficients up to N via f y' = a y f'.
    y=[[I(1),I(0),I(0)]]
    for j in range(1,N+1):
        r=[I(0),I(0),I(0)]
        for i in range(1,j+1):
            if i not in base: continue
            v=base[i]; w=y[j-i]
            for k in range(3):
                for l in range(3):
                    if v[k]!=0 and w[l]!=0:
                        r[(k+l)%3] += ((a+1)*i-j)*v[k]*w[l]/j
        y.append([expand(z) for z in r])
    return y[-1]
def lin(M):
    return [M[0,0],M[1,1],M[2,2],M[0,1],M[0,2],M[1,2]]
def vec(M):
    return [M[0,1],M[0,2],M[1,2]]

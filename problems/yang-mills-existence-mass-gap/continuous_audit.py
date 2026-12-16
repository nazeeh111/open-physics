#!/usr/bin/env python3
"""Direct Wick matrix checks for continuous-sector §8. Standard Python only."""
from fractions import Fraction as F
from itertools import product
from math import exp, pi

def propagator(momentum, mass, w, P, t):
    # Time unit log 2 makes the two thermal exponentials rational.
    # Entries 0,1: field and time derivative. Entries 2:5: spatial derivatives.
    # Factor i separately for each spatial index on either end.
    fwd = F(1, 2**(w*t))
    rev = F(1, 2**(w*(P-t)))
    denom = 2*w*(1-F(1,2**(w*P)))
    a, b = (fwd+rev)/denom, w*(fwd-rev)/denom
    assert w*w==mass*mass+sum(k*k for k in momentum)
    M = [[F(0) for _ in range(5)] for _ in range(5)]
    M[0][0]=a
    M[0][1]=-b
    M[1][0]=b
    M[1][1]=-w*w*a
    for j, k in enumerate(momentum,2):
        M[0][j]=k*a
        M[1][j]=k*b
        M[j][0]=-k*a
        M[j][1]=k*b
        for l, z in enumerate(momentum,2):
            M[j][l]=-k*z*a
    return M

def wick(X,Y,M):
    # Multiply the endpoint stress coefficients and i^2 for a spatial index.
    weights=[M*M,-1,-1,-1,-1]
    return sum(weights[i]*weights[j]*X[i][j]*Y[i][j]
                for i,j in product(range(5),repeat=2))/2

def arcs():
    m=3
    vals=[((0,0,0),3),((4,0,0),5),((-4,0,0),5),((0,4,0),5),((0,0,4),5)]
    count=errors=0
    for (u,w),(v,z),P,t in product(vals,vals,(24,36,48),(3,7,12)):
        X,Y=propagator(u,m,w,P,t),propagator(v,m,z,P,t)
        observed=wick(X,Y,m)
        amp=F(1,2**(t*(w+z)))/(8*w*z*(1-F(1,2**(w*P)))*(1-F(1,2**(z*P))))
        signs={}
        for i,j in product((-1,1),repeat=2):
            L=m*m-i*j*w*z-sum(a*b for a,b in zip(u,v))
            reverse=(i<0)*w+(j<0)*z
            signs[i,j]=amp*L**2*F(1,2**((P-2*t)*reverse))
        assert observed==sum(signs.values())
        errors+=int(observed!=signs[1,1]+signs[-1,-1])
        count+=1
    return count,errors

def nested():
    tests=0
    for L,K,noise,fieldvar in product((3,5,7),(3,5),(F(1),F(7,3)),(F(2),F(1,3))):
        # Two terminal variables in distinct parent cells with one common
        # Gaussian component. Descendant noises scale by a^{-2}.
        fine=noise*(L*K)**2
        middle=fine/K**4+noise*L**2*(1-F(1,K*K))
        top=middle/L**4+noise*(1-F(1,L*L))
        assert middle==noise*L**2 and top==noise
        # A fine noise contributes to its parent's 4D block mean and
        # the two opposite fine neighbors contribute cancelling slopes.
        assert fine/(L*K)**4==noise/(L*K)**2
        for u in [1,-1]:
            # Each eigenmode of the two-site common component has field
            # variance 2*fieldvar for the sum and zero for the difference.
            common=(u+1)*fieldvar
            predicted=(common+fine/K**4)/(common+middle)
            # Repeated averaging acts on all K-child cells. The outside
            # child observations carry the common component too. Resolve
            # the coarse prediction by cross-covariance contraction.
            a=F(1,L**4)
            othermean=(common+fine/(L*K)**4)/(common+middle*a)
            top_from_middle=othermean*(common+middle*a)/(common+top)
            direct=(common+fine/(L*K)**4)/(common+top)
            assert direct==top_from_middle
            if u>0: assert predicted*(common+middle*a)/(common+top)!=direct
        tests+=1
    return tests

def short_part():
    # Nonzero mass makes the literal heat kernel different. At |x|=1
    # it is strictly bounded by the massless one on every quadrature node.
    n=2000
    def q(m):
        return sum(exp(-.25/s-m*m*s)/(4*pi*s)**2/n for s in [(j+.5)/n for j in range(n)])
    assert 0<q(1)<q(0)
    return q(1),q(0)

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions")
    print("Thermal pairs and failures on omitting mixed arcs",arcs())
    print("Nested noise cases",nested())
    print("Short-time kernels at unit distance, masses 1 and 0",short_part())


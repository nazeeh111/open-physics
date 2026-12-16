"""Fixed-size Wilson Fourier controls and compact Lie bracket identities."""
from cmath import exp
from math import pi,asinh,sinh,sin,sqrt
from itertools import product


def cross(a,b):
    x,y,z=a
    u,v,w=b
    return y*w-z*v,z*u-x*w,x*v-y*u


def plus(a,b,t=1.):
    return tuple(x+t*y for x,y in zip(a,b))


def dot(a,b):
    return sum(x.conjugate()*y for x,y in zip(a,b))


def main():
    hess = flips = modes = 0
    for n in range(3,9):
        for freq in product(range(n),repeat=3):
            if not any(freq):
                continue
            p=[2*pi*a/n for a in freq]
            lam=4*sum(sin(t/2)**2 for t in p)
            omega=2*asinh(sqrt(lam)/2)
            v=[sin(t)/sinh(omega) for t in p]
            assert dot(v,v) < 1
            modes+=1
            if p[0]==0 and p[1]==0:
                continue
            k=[exp(1j*z) for z in p]
            d=[z-1 for z in k]
            # Transverse link direction d* a=0 and complex color direction.
            a=[d[1].conjugate(),-d[0].conjugate(),0j]
            c=(1,1j,1+2j)
            z=[(1,2,3),(-1,3,1),(4,-2,2)]
            def y(i):
                return [a[i]*t for t in c]
            def tangent(i,j):
                vel=plus([k[i]*t for t in cross(z[i],y(j))],
                         cross(z[j],y(j)),d[i]/2)
                return [d[i]*t for t in y(j)],vel
            lhs=0
            for i,j in ((0,1),(0,2),(1,2)):
                f,g=tangent(i,j)
                h,l=tangent(j,i)
                lhs+=2*dot(plus(f,h,-1),plus(g,l,-1)).real
            rhs=dot(a,a).real*sum((-2j*sin(t)*dot(c,cross(w,c))).real for t,w in zip(p,z))
            assert abs(lhs-rhs)<1e-8
            flips+=abs(lhs+rhs)>1e-8
            hess+=1
    basis=[tuple(int(i==j) for i in range(3)) for j in range(3)]
    checks=0
    for a,b,c in product(basis,repeat=3):
        lhs=-dot(cross(a,b),c)+dot(cross(a,c),b)
        assert lhs==-2*dot(cross(b,c),a)
        checks+=1
    print(modes,'velocities,',hess,'Hessian checks,',flips,'wrong signs caught')
    print(checks,'Lie bracket identities')
    assert 3 < (2*(1-.08))**2


if __name__=='__main__':
    main()

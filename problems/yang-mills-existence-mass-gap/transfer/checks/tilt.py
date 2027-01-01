"""Exact local and angular checks for the complementary Wilson coefficient.

All averages use integer rays in four dimensions. A degree-six sphere
identity is checked on every monomial before it is used. The current
is computed from signed triples of lattice edges, separately from the
continuum formula. This does not test the volume-uniform error estimate.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

dims=range(4)


def check(b,desc):
    if not b:
        raise ArithmeticError(desc)


def add(a,b):
    return tuple(x+y for x,y in zip(a,b))


def times(k,a):
    return tuple(k*x for x in a)


def unit(i):
    return tuple(int(i==j) for j in dims)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def rotate(i,j,x):
    return add(times(-x[j],unit(i)),times(x[i],unit(j)))


def reflect(n,x):
    return add(x,times(Q(-2*dot(n,x),dot(n,n)),n))


def rays():
    return [x for x in product((0,1,-1),repeat=4) if dot(x,x) in (1,2,4)]


def even(k):
    return prod(range(1,k,2))


def rule(points):
    check(len(points)==48,'quadrature size')
    for a in product(range(7),repeat=4):
        d=sum(a)
        if d>6:
            continue
        # Odd total degree cancels by inversion.
        if d%2:
            check(all(times(-1,x) in points for x in points),'parity')
            continue
        val=sum(Q(prod(x[i]**a[i] for i in dims),dot(x,x)**(d//2))
                for x in points)/48
        target=0 if any(i%2 for i in a) else Q(prod(map(even,a)),prod(range(4,d+4,2)))
        check(val==target,('spherical moment',a))


def stencil(i,j,offset,a,b,da,db):
    # Face based at x+offset. Take the coefficient of the small mesh in
    # the cubic source. Signed logs are in order i, j, reversed i, reversed j.
    entries=[]
    for u,v,sign in ((i,offset,1),(j,add(offset,unit(i)),1),
                     (i,add(offset,unit(j)),-1),(j,offset,-1)):
        entries.append((sign*a[u],sign*b[u],sign*da(v)[u],sign*db(v)[u]))
    result=[0]*4
    zeroth=[0]*4
    for i,j,k in combinations(dims,3):
        for s,t,u in ((i,j,k),(k,i,j),(j,k,i)):
            c,d,cp,dp=entries[s]
            f,g,fp,gp=entries[t]
            sign=(1,1,-1,-1)[u]
            result[u]+=sign*(cp*g+c*gp-dp*f-d*fp)
            zeroth[u]+=sign*(c*g-d*f)
    return result,zeroth


def lattice(a,b,da,db):
    field=[0]*4
    const=[0]*4
    for i,j in combinations(dims,2):
        for offset,links in (((0,0,0,0),((i,0),(j,3))),
                             (times(-1,unit(j)),((i,2),)),
                             (times(-1,unit(i)),((j,1),))):
            diff,low=stencil(i,j,offset,a,b,da,db)
            for e,slot in links:
                field[e]+=diff[slot]
                const[e]+=low[slot]
    check(not any(const),'constant stencil')
    return tuple(field)


def angular(points,n,swap):
    def A(x):
        return rotate(2,3,x) if swap else rotate(0,1,x)

    def B(x):
        w=reflect(n,x)
        return reflect(n,rotate(0,1,w) if swap else rotate(2,3,w))

    mag=spin1=spin3=cross=0
    for x in points:
        r2=dot(x,x)
        a,b=A(x),B(x)
        P=dot(a,b)
        comm=add(A(b),times(-1,B(a)))
        grad=times(-1,add(A(b),B(a)))
        radial=times(Q(P,r2),x)
        low=times(Q(1,6),grad)
        one=add(times(6,comm),times(8,low))
        three=times(8,add(radial,times(-1,low)))

        def da(y):
            return add(A(y),times(Q(-4*dot(x,y),r2),a))

        check(lattice(a,b,da,B)==add(one,three),('lattice current',x,n,swap))
        mag+=Q(dot(a,a)*dot(b,b)-P**2,r2*r2)
        spin1+=Q(dot(one,one),r2)
        spin3+=Q(dot(three,three),r2)
        cross+=Q(dot(one,three),r2)
    check(cross==0,'orthogonal harmonics')
    return (spin1/4+spin3/16)/48,mag/48


def main():
    points=rays()
    rule(points)
    for n in ((0,0,1,0),(1,0,1,0),(1,0,5,0),(1,0,6,0),
              (1,-2,3,-4),(-2,3,0,0),(0,3,4,5)):
        horizontal=n[0]**2+n[1]**2
        vertical=n[2]**2+n[3]**2
        tilt=Q(4*horizontal*vertical,(horizontal+vertical)**2)
        e,m=angular(points,n,False)
        check((e,m)==angular(points,n,True),'second core')
        check(e==Q(29,6)*tilt and m==(4+tilt)/24,'angular contributions')
        check(e/8-m/2==(7*tilt-1)/12,'relative sign')
        print(n,'tilt',tilt,'current',e,'quartic',m,'signed factor',7*tilt-1)
    print('All sphere monomials through degree six and 672 lattice currents verified.')


if __name__=='__main__':
    main()

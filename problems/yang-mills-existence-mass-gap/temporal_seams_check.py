"""SU(2) coefficient identities for tree-gauge seam variations."""
from itertools import product


def mul(a,b):
    w,x,y,z=a
    t,p,q,r=b
    raw=(w*t-x*p-y*q-z*r, w*p+x*t+y*r-z*q,
         w*q+y*t+z*p-x*r, w*r+z*t+x*q-y*p)
    assert all(t % 2==0 for t in raw)
    return tuple(t//2 for t in raw)


def minus(a,b):
    return tuple(x-y for x,y in zip(a,b))


def conj(a):
    return (a[0],-a[1],-a[2],-a[3])


def conjby(a,b):
    return mul(mul(a,b),conj(a))


def comm(a,b):
    return minus(mul(a,b),mul(b,a))


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def main():
    group = list(product((-1,1),repeat=4))
    basis = [tuple(2*int(i==j) for i in range(4)) for j in range(4)]
    group.extend(tuple(sign*x for x in b) for sign in (1,-1) for b in basis)
    seam = errors = scores = transport = 0
    for v,m in product(group,repeat=2):
        xi=basis[1]
        plain=mul(v,m)[0]
        cross=mul(mul(mul(xi,v),xi),m)[0]
        first=comm(xi,v)
        second=mul(comm(xi,first),m)[0]
        assert second == -mul(first,comm(xi,m))[0]
        mix=mul(mul(first,xi),m)[0]
        for p,q in ((1,1),(0,3),(2,1),(1,4)):
            direct=-(p*p+q*q)*plain-2*p*q*cross
            estimate=p*p*second-2*p*(q-p)*mix-(q-p)**2*plain
            assert direct==estimate
            errors += direct != p*p*second-(q-p)**2*plain
            seam+=1

        # Q at the preceding vertex is v Q v^{-1} with v the
        # preceding spatial link. The temporal gradient is left translated.
        img=(0,)+m[1:]
        for x in basis[1:]:
            incoming=dot((0,)+conjby(v,m)[1:],conjby(v,x))
            assert incoming==dot(img,x)
            transport+=1
            # d/dt Re(e^{tx}m) <x,Im(e^{tx}m)> at 0, times 4.
            dm=mul(x,m)
            val=dm[0]*dot(x,m)+m[0]*dot(x,dm)
            assert val==2*(m[0]*m[0]-(dot(x,m)//2)**2)
            assert val >= 2*(4-2*dot(img,img))
            scores+=1
    assert errors
    print(f'{seam} seam second derivatives, {errors} rejected mixed-term omissions')
    print(f'{scores} score observables, {transport} incoming transports')


if __name__ == '__main__':
    main()

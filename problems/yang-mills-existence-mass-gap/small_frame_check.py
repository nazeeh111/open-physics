"""Exact quaternion controls for transition matching and the variance frame."""
from fractions import Fraction as Q
from itertools import product


def mul(a,b):
    u,x,y,z=a
    v,d,e,f=b
    return (u*v-x*d-y*e-z*f,u*d+x*v+y*f-z*e,
            u*e-x*f+y*v+z*d,u*f+x*e-y*d+z*v)


def inv(a):
    w,x,y,z=a
    return w,-x,-y,-z


def lin(c,E):
    return tuple(sum(a*b for a,b in zip(c,values)) for values in zip(*E))


def sq(a):
    return sum(t*t for t in a)


def main():
    one=(1,0,0,0)
    i,j,k=(0,1,0,0),(0,0,1,0),(0,0,0,1)
    u=(Q(1,3),Q(2,3),Q(2,3))
    v=(u[1],-u[0],0)
    C=[a*a for a in u]
    Cp=[2*a*b for a,b in zip(u,v)]
    assert sum(C)==1 and sum(Cp)==0
    stats=dict(triangle=0, tree=0, variance=0, derivative=0, wrong_order=0, missing_center=0)
    for E in product((one,i,j,k,inv(i),inv(j),inv(k)),repeat=3):
        a,b,c=E
        T=mul(inv(a),b)
        U=mul(inv(b),c)
        assert mul(T,U)==mul(inv(a),c)
        stats["triangle"]+=1
        h1=inv(T)
        h2=mul(inv(U),h1)
        assert a==mul(b,h1)==mul(c,h2)
        stats["tree"]+=1
        stats["wrong_order"]+=mul(c,mul(h1,inv(U)))!=a
        m=lin(C,E)
        residual=[tuple(z-x for z,x in zip(e,m)) for e in E]
        assert sq(m)+sum(w*sq(y) for w,y in zip(C,residual))==1
        assert lin(Cp,E)==lin(Cp,residual)
        stats["variance"]+=1
        stats["derivative"]+=1
        stats["missing_center"]+=sq(m)+sum(w*sq(e) for w,e in zip(C,E))!=1
    assert stats["wrong_order"]>0 and stats["missing_center"]>0
    print(stats)


if __name__=="__main__":
    main()

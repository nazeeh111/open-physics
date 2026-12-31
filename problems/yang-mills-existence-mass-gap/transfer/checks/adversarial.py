"""Museum of failures for the sign test and the conditional estimates.

Exact rational regressions except for separate high precision checks of
heat scores. The decimal evaluations are not interval proofs.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from itertools import product
import json


def matrix_control():
    # Two atoms. The second squared vector component is rational.
    a,b,r=Q(1,4),Q(3,4),Q(1,2)
    p=lambda x:x*(1-x)*(r-x)
    diag=4*p(a)+Q(4,3)*p(b)
    im=4*p(a)-Q(4,3)*p(b)
    assert diag==Q(1,8) and im==Q(1,4) and diag-abs(im)==-Q(1,8)
    # Replacing the full test by just the diagonal loses the sign.
    assert diag**2-im**2<0
    # Paired complex marks from the source-rank argument. m_{ij} in {1,±i}.
    Z=1+b**24
    W=Q(1,2)/Z
    s=b**2
    rev=bad=0
    for i,j in product([0,1],repeat=2):
        # Use phases in units of pi/2. Correct second product has phase i-j.
        rev+=s**2*Q(1,Z)
        bad+=(-1 if (j-i)%2 else 1)*s**2*Q(1,Z)
    assert (2*s/Z)**2==2*W*rev
    assert bad==0
    return {"diagonal":str(diag),"off_diagonal_imaginary":str(im),
            "least_eigenvalue":str(diag-im),"reversed_indices":"equality",
            "wrong_order_rhs":str(bad)}


def four_wall_exact():
    # Rational spectra with an insertion D_kl = -epsilon_l k_l.
    # Orthogonal diagonalizer via signed Hadamard characters of Z2 x Z2.
    labels=range(4)
    chi=lambda a,i:(-1)**((a&i).bit_count())
    def kernel(v):
        return [[sum(chi(x,i)*chi(y,i)*v[i] for i in labels)/4
                 for y in labels] for x in labels]
    count=0
    for a,b,offset in product([Q(1,3),Q(1,7),Q(13,14)],
                               [Q(1,2),Q(1,9),Q(13,14)],
                               [Q(0),Q(7,3),Q(-9)]):
        k=[Q(1),a,b,a*b]
        f=[z**5 for z in k]
        ene=[offset+t for t in (Q(0),1-a,1-b,2-a-b)]
        W=[i*i*j*j for i,j in zip(k,f)]
        K,F=kernel(k),kernel(f)
        dk=kernel([-x*e for x,e in zip(k,ene)])
        z=s1=s2=s12=Q(0)
        for i,j,h,l in product(labels,repeat=4):
            w=K[i][j]*F[j][h]*K[h][l]*F[l][i]
            assert w>0
            x,y=dk[i][j]/K[i][j],dk[h][l]/K[h][l]
            z+=w
            s1+=w*x
            s2+=w*y
            s12+=w*x*y
        var=z*sum(w*e**2 for w,e in zip(W,ene))-sum(w*e for w,e in zip(W,ene))**2
        assert z==sum(W) and s1==s2
        assert z*s12-s1*s2==var>0
        count+=1
    return count


def poisson_limit():
    # Fixed R_a has eigenvalues (1,e^-a). Compare proxy scores to the physical
    # energy variance, all four intervals evaluated independently, P=10.
    with localcontext() as ctx:
        ctx.prec=80
        def heat(y,i,j):
            return (1+(y if i==j else -y))/2
        P=D(10)
        exact=(-P).exp()/(1+(-P).exp())**2
        last=None
        rows=[]
        for n in (1,4,16,64,256,1024,4096):
            a=D(1)/n
            mu=(1-(-a).exp())/a
            k=(-1-mu).exp()
            gap=P/2-2
            assert 2*(2+gap)==P
            f=(-1-(gap-1)*mu).exp()
            z=p=q=c=D(0)
            for i,j,m,l in product([0,1],repeat=4):
                x,y=heat(k,i,j),heat(k,m,l)
                w=x*heat(f,j,m)*y*heat(f,l,i)
                u=(-1 if i==j else 1)*mu*k/(2*x)
                v=(-1 if m==l else 1)*mu*k/(2*y)
                z+=w;p+=w*u;q+=w*v;c+=w*u*v
            score=c/z-p*q/(z*z)
            target=mu**2*(k*f)**2/(1+(k*f)**2)**2
            assert abs(score-target)<D('1e-74')
            err=abs(score-exact)
            if last: assert err<last
            assert err<D('0.001')*a
            last=err
            rows.append([n,format(score,".18e"),format(err,".18e")])
        return rows


def separate_settings():
    # The apparent inverse gap diverges along a dense nested sequence.
    # T_n=n/(n+1) on the nth coordinate. The Hamiltonian has positive
    # eigenvalues log(1+1/n) tending to zero and a separate simple vacuum.
    for n in [1,2,3,17,100,10000]:
        r=Q(n,n+1)
        assert all((1-Q(i,i+1))*(r-Q(i,i+1))>=0 for i in range(1,n+1))
        x=Q(n+1,n+2)
        assert x*(1-x)*(r-x)<0
    # Two vacuum lines remain invisible. A one-dimensional space passes too.
    assert all((1-Q(1))*(r-Q(1))==0 for r in (Q(1,3),Q(1,2)))
    return "six strict failures on extending the finite span"


def repaired_controls():
    a,b=Q(17,10),Q(4,3)
    s=2/(2-a)
    u=lambda t:2*(1+s)/(3-t)
    assert s==Q(20,3) and u(b)==Q(46,5)<10<u(a)==Q(460,39)
    # Components of the non-equivariant coarse prediction example.
    X=(8,-12,8,-2)
    A=[Q(x)-Q(1,2) for x in X]
    lag=lambda i,k:Q(i+1,5)**k
    for k,missing in enumerate((Q(1,2),Q(3,10),Q(1,5)),start=1):
        assert sum(Q(x,2)*lag(i,k) for i,x in enumerate(X))==0
        assert sum((y*y-x*x)*lag(i,k) for i,(x,y) in enumerate(zip(X,A)))==missing
    # Three translated planes can fail at different slices.
    squares=range(9)
    large=[{x for x in squares if x%3!=j} for j in range(3)]
    assert not set.intersection(*large) and all(len(s)>=5 for s in large)
    # Three moments of the spin-two density factor for the derivative stress.
    # int_0^1 z^j (1-z)^(3/2)(2+3z) dz
    def mom(j):
        b=Q(2,5)
        for i in range(1,j+1): b*=Q(2*i,2*i+5)
        return b*(2+3*Q(2*(j+1),2*(j+1)+5))
    assert 2*mom(1)/mom(0)==Q(2,3)
    assert mom(2)/mom(0)==Q(16,99)
    return dict(original=str(u(b)),envelope=str(u(a)),survivors=0,
                derivative=[str(2*mom(1)/mom(0)),str(mom(2)/mom(0))])


def thermal_tail():
    # Physical first gap log4 with an exponentially many-level thermal mixture.
    ans=[]
    for P in (4,16,64,256):
        w=Q(3,4)**P
        z=2+w
        assert sum([1/z,1/z,w/z])==1
        assert 1/z**2>=Q(1,9)
        ans.append((P,str(round(float(1/z),9))))
    return ans


if __name__=="__main__":
    if not __debug__: raise RuntimeError("Enable assertions.")
    print(json.dumps(dict(matrices=matrix_control(),exact_four_wall_cases=four_wall_exact(),
                          proxy=poisson_limit(),nested=separate_settings(),
                          repairs=repaired_controls(),thermal=thermal_tail()),indent=2))

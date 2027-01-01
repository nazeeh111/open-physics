"""Integer certificate for radial transport fields. Python standard library only.
Input arrays store four continuous, piecewise-linear profiles at scale 10**9.
All maxima cover real intervals, including all angles and radial directions.
"""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import json
S=10**9

def up(a,b):
    assert b>0
    return -((-a)//b)

def cubic(a,b,c,l,h):
    """Upper bound for a*m**3+b*m**2+c*m on the real interval [l,h]."""
    v=max(l*(c+l*(b+l*a)),h*(c+h*(b+h*a)))
    if not a:
        if b<0 and 2*b*l+c>0 and 2*b*h+c<0:
            return max(v,up(c*c,-4*b))
        return v
    discr=b*b-3*a*c
    if discr<=0:return v
    # The negative sign gives negative second derivative for either sign of a.
    t=-b-isqrt(discr)
    left=t//(3*a)
    right=(t-1)//(3*a)
    i=max(l,min(left,right));j=min(h,max(left,right)+1)
    if i>=j:return v
    # Cubic Bernstein upper bound over the root's integer bracket.
    u=i*(c+i*(b+i*a));w=j*(c+j*(b+j*a))
    u1=u+up((j-i)*(c+i*(2*b+3*a*i)),3)
    w1=w+up((i-j)*(c+j*(2*b+3*a*j)),3)
    return max(v,u,w,u1,w1)

def read(f):
    data=json.loads(Path(f).read_text())
    n=data['steps']
    profiles=[data[letter] for letter in 'abce']
    assert type(n) is int and n>=1
    for a in profiles:
        assert len(a)==4*n+1 and a[0]==a[-1]==0
        assert all(type(x) is int for x in a)
    return n,profiles

def spread(n,a):
    # Integral of 3 r^2 sup_{|s-r|<=1} |a(s)| by a stepwise majorant.
    return F(sum(((i+1)**3-i**3)*max(abs(t) for t in a[max(0,i-n):i+n+2])
                 for i in range(5*n)),S*n**3)

def coefficients(n,profiles,M,R):
    # r=R/M. Arc variables m=M*mu and W=M**2*w.
    # All coefficients are multiplied by S*R*M**3.
    j=R*n//M
    values=[]
    for p in profiles:
        slope=n*(p[j+1]-p[j])
        values.append((M*p[j]+slope*(R-M*j//n),slope))
    (a,da),(b,db),(c,dc),(e,de)=values
    c0=(-(da+db)*R-2*(a+b))*M**3-(c+3*e)*R*M**2
    c1=((6*a+2*b)*R-(dc+de)*R*M-2*c*M)*M
    c2=2*(da*R-a)*M+5*c*R
    c3=dc*R-2*c
    w0=((-da+db)*R+2*b)*M+5*e*R
    w1=2*c+de*R
    # Change in r with mu,w fixed. On this bin the profiles are affine.
    price=4*abs(a-da*R)+2*abs(b-db*R)+2*abs(c-dc*R)
    assert R>1 or price==0
    L=6*abs(da)+2*abs(db)+4*abs(dc)+3*abs(de)+(up(price*M,(R-1)**2) if R>1 else 0)
    return c0,c1,c2,c3,w0,w1,L

def radial(data,H=F(33,50),M=1600,step=2):
    n,profiles=data
    assert M%(2*n)==0 and step>=1 and (H*M).denominator==1
    assert 0<H<=F(4,5)
    # The radial cone loss is Lipschitz by the product rule.
    lip=(3*H*H/(2*(2-H))+H**3/(2-H)**2)/24
    price=up(lip.numerator*S,lip.denominator)
    T0=int(H*M)
    bins=[]
    for T in range(2*M-T0,2*M+T0,step):
        V=min(2*M+T0,T+step)
        d=max(T-2*M,2*M-V,0)
        bins.append((T,V,S*M*(T0-d)**2*(T0+2*d),24*T))
    total=0
    for R in range(1,4*M,2):
        c0,c1,c2,c3,w0,w1,L=coefficients(n,profiles,M,R)
        # Outside the support of the cone the worst case is W=m^2 or W=M^2.
        top=max(w0*M*M+cubic(c3,c2,c1+w1*M*M,-M,M),
                cubic(c3+w1,c2+w0,c1,-M,M))
        for T,V,numerator,denominator in bins:
            if V<R-M or T>R+M:continue
            l=max(-M,R-V)
            h=min(M,R+V,up(R*R+M*M-T*T,2*R))
            if h<l:continue
            # W=s^2-R^2+2Rm with T<=s<=V. Affine in s^2 for each m.
            p=c2+2*R*w1
            q=c1+2*R*w0
            if w0+w1*l>=0 and w0+w1*h>=0:
                u=V*V-R*R
                v=w0*u+cubic(c3,p,q+w1*u,l,h)
            elif w0+w1*l<=0 and w0+w1*h<=0:
                u=T*T-R*R
                v=w0*u+cubic(c3,p,q+w1*u,l,h)
            else:
                u=T*T-R*R
                v=w0*u+cubic(c3,p,q+w1*u,l,h)
                u=V*V-R*R
                v=max(v,w0*u+cubic(c3,p,q+w1*u,l,h))
            top=max(top,v+up(R*numerator,denominator))
        value=up(c0+top,R*M**3)+up(price+L,M)
        total+=((R+1)**3-(R-1)**3)*max(0,value)
    return F(total,S*M**3)

if __name__=='__main__':
    import sys
    if not __debug__:raise ValueError('Enable assertions')
    data=read(sys.argv[1]);n,profiles=data
    print('support',*[str(spread(n,a)) for a in profiles],flush=True)
    value=radial(data,F(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
    print('integral',value,'x10^9 up',up(value.numerator*S,value.denominator),flush=True)

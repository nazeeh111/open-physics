"""Exact checks of leading coefficients for given real lists, including every allocation."""
from pathlib import Path
import json
from verify_lower import check,LN2,Q,rat

S=10**10
G=10**9
R=S*G
P=10**16
LOG2=LN2.l*P//Q

def loground(a,b):
    """An integer l with l <= P*log(a/b) <= l+err (err=512 for this file)."""
    check(a>0 and b>0)
    i=a.bit_length()-b.bit_length()
    if i>=0:b<<=i
    else:a<<=-i
    if a<b:
        a*=2
        i-=1
    check(-128<=i<=128 and b<=a<2*b)
    # Lower Horner bound for log of normalized argument. For u<=1/3
    # the omitted terms beginning at power 37 have scaled sum below 1.
    u=(a-b)*P//(a+b)
    v=u*u//P
    y=0
    for j in range(35,0,-2):y=P//j+v*y//P
    # For the power of two use a lower bound in either sign.
    return (2*u*y)//P+i*(LOG2 if i>=0 else LOG2+2)

def profile(k,rows):
    """Enclose P*k times the potential maximum of the empirical measure."""
    m=sum(w for x,w in rows)
    if m==0:return (0,0)
    def value(lo,hi):
        vals=[(max(abs(lo-x),abs(hi-x)),w) for x,w in rows]
        upper=sum(w*(loground(d,R)+512) for d,w in vals)-k*P*lo//R
        c=lo if all(x!=lo for x,w in rows) else hi
        lower=sum(w*loground(abs(c-x),R) for x,w in rows)-(k*P*c+R-1)//R
        return lower,upper
    low,high=value(0,0)
    for j,(x,_) in enumerate(rows):
        y=rows[j+1][0] if j+1<len(rows) else 2*R
        lo=x;hi=y
        credit=0
        while hi-lo>1:
            c=(lo+hi)//2
            # P times derivative, rounded down termwise.
            mid=sum(w*R*P//(c-z) for z,w in rows)-k*P
            if mid>0:lo=c
            elif mid+len(rows)<0:hi=c
            else:
                lo=hi=c
                credit=2*len(rows)
        a,b=value(lo,hi)
        low=max(low,a);high=max(high,b+credit)
    return low,high

def check_example(record):
    k=record['k'];check(type(k) is int and 2<=k<=10**6)
    r=k//2;s=k-r
    arrays=[]
    lo=[];hi=[]
    for side in ('A','B'):
        a=record[side]
        h=0;b=0
        for x,w in a:
            check(type(x) is int and type(w) is int and h<x<2*S and 0<w<=k)
            h=x;b+=w
            check(b<=k)
            y=loground(x,S)
            z=(-P*(S+x))//S
            lo.extend([max(y,z)]*w)
            hi.extend([max(y+512,z+1)]*w)
        arrays.append([(x*G,w) for x,w in a])
    check(0<b<=r and len(lo)==2*b+r)
    lo.sort();hi.sort()
    check(hi[b-1]<loground(45,100),'outside singleton range')
    a,A=profile(k,arrays[0])
    b1,B=profile(k,arrays[1])
    # log base such that lim K/q^h = base^(k/4).
    d=k*k*P
    lower=4*r*s*LOG2+4*k*sum(lo[:b])-4*s*A-4*r*B
    upper=4*r*s*(LOG2+2)+4*k*sum(hi[:b])-4*s*a-4*r*b1
    check(lower<=upper)
    # Find decimal enclosure solely by comparing integer logs.
    left=1;right=100*10**6
    while right-left>1:
        pivot=(left+right)//2
        if rat(pivot,10**6).ln().h*d<=Q*lower:left=pivot
        else:right=pivot
    check(rat(left,10**6).ln().h*d<=Q*lower)
    while rat(right,10**6).ln().l*d<=Q*upper:right+=1
    check(right-left<=2,'tightness')
    print(k,(b+r,b),'millionths',left,right,flush=True)
if __name__=='__main__':
    check((LOG2+2)*Q>=LN2.h*P and LOG2*Q<=LN2.l*P)
    rows=json.loads(Path('quantiles.json').read_text())
    check([r['k'] for r in rows]==[15,32,64,128,256,512])
    for record in rows:
        check_example(record)

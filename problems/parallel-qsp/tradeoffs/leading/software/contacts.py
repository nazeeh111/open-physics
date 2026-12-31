#!/usr/bin/env python3
"""Numerical proposal of the four contacts and exact checks on nearby inputs.

Decimal arithmetic only proposes a polynomial, rounded to a dyadic grid.
The independent finite verification below uses integer logarithm bounds and
exact signs. It makes no claim that the polynomial is globally extremal.
"""
from decimal import Decimal as D, localcontext
from itertools import product
from math import prod

from transfer import logs, require

SCALE = 1 << 88
DISPLAY = 10**7


def parameters():
    lam = D('1.20')
    for _ in range(10):
        e = (2*lam).exp()
        lam -= ((lam-1)*e-(lam+1))/((2*lam-1)*e-1)
    alpha = D('0.81')
    for _ in range(10):
        g = 2*(lam+1)*(-1-alpha-lam).exp()
        alpha -= (alpha**2+1-lam**2-g)/(2*alpha+g)
    return lam,alpha,alpha**2+1-lam**2


def solve(rows):
    """Solves an augmented linear system in place by pivoted elimination."""
    size = len(rows)
    for j in range(size):
        p = max(range(j,size),key=lambda i:abs(rows[i][j]))
        rows[j],rows[p] = rows[p],rows[j]
        pivot = rows[j][j]
        rows[j] = [x/pivot for x in rows[j]]
        for i in range(size):
            if i!=j:
                factor = rows[i][j]
                rows[i] = [x-factor*y for x,y in zip(rows[i],rows[j])]
    return [row[-1] for row in rows]


def proposal(n):
    """Seven equations, adding the stationary point of k to the six in the paper."""
    lam,alpha,J = parameters()
    eps = D(1)/n
    ell = (2*n/J).ln()

    def evaluate(state,values=False):
        p,q,eta,t1,t2,t3,t4 = state
        r = (-(ell+eta)/(n-3)).exp()
        A,B = 2/(1+r),2*r/(1+r)

        def left(t,derivative=False):
            poly = t*t+p*t+q
            opposite = 1-eps*A*t/2
            if derivative:
                return ((2*t+p)/poly - (1-3*eps)/(1-eps*t)
                        - eps*A/(2*opposite))
            return (1-eps*t)**(n-3)*poly*opposite

        def right(t,power=1,derivative=False):
            g = 1-eps*B*t/2
            opposite = g*g+eps*A*p*g/2+eps**2*A**2*q/4
            if derivative:
                slope = -eps*B*(g+eps*A*p/4)
                return (power*(1/t+slope/opposite)
                        -(1-3*power*eps)/(1-eps*t))
            return (1-eps*t)**(n-3*power)*(t*opposite)**power

        if values:
            cost2 = n*(1+r)/r**2*right(t4,2)/(left(0)*right(t3))
            return r,cost2
        return [left(t1)+left(0),left(t2)-left(0),
                J*(-eta).exp()*B/A**2*right(t3)-left(0),
                left(t1,True),left(t2,True),
                right(t3,1,True),right(t4,2,True)]

    x = [-2*alpha,J,D(-1),alpha+1-lam,alpha+1+lam,D(1),D(2)]
    step = D('1e-27')
    for _ in range(15):
        residual = evaluate(x)
        if max(map(abs,residual))<D('1e-50'):
            break
        jac = [[-f] for f in residual]
        for j in range(7):
            plus = evaluate([w+step*(j==i) for i,w in enumerate(x)])
            minus = evaluate([w-step*(j==i) for i,w in enumerate(x)])
            for k in range(7):
                jac[k].insert(j,(plus[k]-minus[k])/(2*step))
        x = [w+dw for w,dw in zip(x,solve(jac))]
    require(max(map(abs,evaluate(x)))<D('1e-49'),'Newton residual')
    r,cost2 = evaluate(x,True)
    p,q = x[:2]
    disc = (p*p-4*q).sqrt()
    a,b = (-p-disc)/2,(-p+disc)/2
    d = r/(1-eps/5)
    roots = [-1+2*eps*a/(1+d),-1+2*eps*b/(1+d),
             1-2*(d-r)/(1+d),(1-d)/(1+d)]
    constant = D(11)/48-13*alpha/24+alpha**2/6-J/12
    correction = (3*ell/(4*n)
                  + (ell**2/16+(2-alpha/4)*ell+constant)/(n*n))
    difference = (cost2*D(1).exp()*J/(8*n)).ln()/2 - correction
    return tuple(int((z*SCALE).to_integral_value()) for z in roots),difference


def norm(roots,counts):
    """Log of the peak, omitting the common grid denominator per root."""
    rows = sorted((x,m) for x,m in zip(roots,counts) if m)
    cells = [(-SCALE,-SCALE),(SCALE,SCALE)]
    for (left,_),(right,_) in zip(rows,rows[1:]):
        while right-left>1:
            t=(left+right)//2
            denominator = prod(t-x for x,m in rows)
            numerator = sum(m*(denominator//(t-x)) for x,m in rows)
            if denominator*numerator > 0:
                left=t
            else:
                right=t
        cells.append((left,right))
    lower,upper = [],[]
    for left,right in cells:
        t = right if any(left==x for x,m in rows) else left
        lower.append(sum(m*logs(abs(t-x))[0] for x,m in rows))
        upper.append(sum(m*logs(max(abs(left-x),abs(right-x)))[1] for x,m in rows))
    return max(lower),max(upper)


def verify(n,roots):
    require(len(set(roots))==4 and max(map(abs,roots))<SCALE,'input')
    full=(1,1,1,n-3)
    lo,hi=norm(roots,full)
    results=[]
    for i,j in product((0,1),repeat=2):
        f=(0,i,j,n//2-i-j)
        g=tuple(m-u for m,u in zip(full,f))
        require(min(f+g)>=0 and sum(f)==sum(g)==n//2,'allocation')
        a,b=norm(roots,f)
        c,d=norm(roots,g)
        low = 2*(a+c-hi+logs(DISPLAY)[0])-logs(n)[1]
        high = 2*(b+d-lo+logs(DISPLAY)[1])-logs(n)[0]
        results.append((low,high,i,j))
    results.sort()
    low,high,i,j=results[0]
    require(all(high<r[0] for r in results[1:]),'winning row')
    left,right=0,1
    while 2*logs(right)[0]<=high:
        right*=2
    while right-left>1:
        t=(left+right)//2
        if 2*logs(t)[1]<=low:
            left=t
        else:
            right=t
    require(left>0 and 2*logs(left)[1]<=low<=high<2*logs(left+1)[0],
            ('insufficient precision',n,i,j))
    return left,i,j


def display(k):
    return f'{k//DISPLAY}.{k%DISPLAY:07d}'


if __name__=='__main__':
    with localcontext() as ctx:
        ctx.prec=84
        for n in (32,128,512,1024,2048,2**20):
            roots,residual=proposal(n)
            k,i,j=verify(n,roots)
            print('n',n,'root numerators / 2^88',*roots)
            print('certified',f'[{display(k)}, {display(k+1)})',
                  'first factor receives',i,j,'at sites two and three')
            print('diagnostic log series residual',f'{residual:.7g}',flush=True)

# An additional rational example. Its coordinates were chosen near the
# outer limiting endpoint of the admissible interval. Only the optimum
# on this particular input is claimed.
if __name__=='__main__':
    example106=(-309037510166894643805873203,-305038360061150188455553446,
                 308683245535687740964298709,8279614106396054815229601)
    k,i,j=verify(106,example106)
    require((k,i,j)==(38727015,1,0),'degree 106')
    print('n 106 certified',f'[{display(k)}, {display(k+1)})')

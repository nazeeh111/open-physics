"""Adversarial examples for cuts.tex. Requires Python 3.11+.

The circle, odds and finite two-direction predictions are checked with
rationals in a four-dimensional order-two Wilson model. Entropy, response
allocation and SU(2) quadrature diagnostics use ordinary floating point.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import atanh,cos,exp,fsum,log,pi,sin,sqrt,tanh
from pathlib import Path
import runpy

root=Path(__file__).resolve().parent
def need(ok,why):
    if not ok:raise ArithmeticError(why)
def close(a,b,tol=3e-12):
    need(abs(a-b)<=tol*max(1,abs(a),abs(b)),(a,b))
def KL(p,q):
    return fsum(float(a)*log(float(a/b)) for a,b in zip(p,q,strict=True) if a)

def swap(tab):
    # Binary conditional table. T is tanh of the half log odds.
    joint=[Q(a,sum(tab)) for a in tab]
    a,b,c,d=joint
    x=a+b,c+d
    y=a+c,b+d
    ref=[u*v for u,v in product(x,y)]
    W0=[a*b for a,b in product(joint,repeat=2)]
    W1=[joint[2*i+l]*joint[2*k+j] for i,j,k,l in product((0,1),repeat=4)]
    R=[u*v for u,v in product(ref,repeat=2)]
    mix=[(p+q)/2 for p,q in zip(W0,W1)]
    T=abs(a*d-b*c)/(a*d+b*c)
    score=defaultdict(Q)
    for p,q in zip(W0,W1):
        z=abs(p-q)/(p+q)
        need(z==0 or z==T,"swap odds")
        score[z]+=p
    need(sum(score.values())==1,"pair probabilities")
    info=KL(joint,ref)
    div=KL(W0,mix)
    close(2*info,div+KL(mix,R))
    psi=lambda z:((1+z)*log(1+z)+(1-z)*log(1-z))/2
    close(div,fsum(float(w)*psi(float(z)) for z,w in score.items()))
    need(sum(float(z*z*w) for z,w in score.items())<=4*info+2e-14,"quadratic entropy")
    # For binary marginals all centered functions are scalar multiples
    # of a centered sign. Check the sampled excess with various caps.
    for cap in (0,T/3,T,1):
        excess=sum(w*max(z-cap,0) for z,w in score.items())
        deficit=abs(a*d-b*c)-excess/2
        if deficit>0:need(deficit**2<=cap**2*x[0]*x[1]*y[0]*y[1],"swap covariance")
    return score,info

def optimal(data,level):
    # For a common price, directly invert the decreasing derivative
    # on each constant-probability interval in tanh coordinates.
    u=[]
    for z in data:
        prev=0.
        m=float(sum(z.values()))
        for t,w in sorted(z.items()):
            t=float(t)
            if level>=m*(1-prev*prev):break
            if level>=m*(1-t*t):
                prev=sqrt(max(0,1-level/m))
                break
            prev=t
            m-=float(w)
        u.append(atanh(prev))
    return u

def allocation(data):
    def cost(weights):
        return fsum(float(p)*max(float(y)-tanh(v),0) for a,v in zip(data,weights) for y,p in a.items())
    for price in (.04,.125,.318,.71,1.2):
        u=optimal(data,price)
        v=sum(u)
        base=cost(u)
        for i,j in product(range(len(u)),repeat=2):
            if i==j:continue
            for share in (.001,.05,.5,1.):
                res=u.copy()
                res[i]-=share*u[i]
                res[j]+=share*u[i]
                need(cost(res)>=base-1e-11,"allocation")
        # Integrate the layer cake independently using each curve's
        # inverse above the common price and the tangent identity.
        s=0.
        for d,t in zip(data,u):
            for z,p in d.items():s+=float(p)*(float(z)-min(float(z),tanh(t)))
        close(s,base)
        if v>1e-12:
            equal=[v/len(u)]*len(u)
            need(cost(equal)>=base-1e-11,"equal length comparison")
    return 5

def wilson():
    dep=runpy.run_path(str(root/'prediction.py'))
    T,_,test=dep['factor']()
    power,mat,tr=dep['matrix_pow'],dep['matmul'],dep['trace']
    bits=list(product((0,1),repeat=2))
    idx=range(4)
    P,d,n,s,w=80,3,3,2,1
    K=[power(T,i) for i in range(P+1)]
    Z=tr(K[P])
    t=lambda i:s//2+i*d
    b=lambda i:P//2-t(i)
    B=[[T[i][j]*Q((5*i+3*j+2*i*j)%13-6,6) for i in idx] for j in idx]
    def product3(r,u):return mat(mat(K[r],B),K[u-w])
    def H(r,u):
        F=product3(r,u)
        return sum(F[i][j]**2*Q(K[P-r-u][i][j],K[r+u][i][j]) for i,j in product(idx,repeat=2))/Z
    def alone(r,u):
        need(r+u==P,'single cut')
        F=product3(r,u)
        return sum(F[i][i]**2/K[P][i][i] for i in idx)/Z
    def C(r):
        return tr(mat(mat(mat(list(zip(*B)),K[2*r]),B),K[P-2*w-2*r]))/Z
    # The second differences use true reflected traces, including
    # both signs of transfer energy difference, with an asymmetric mark.
    near=[H(t(i),b(n))-alone(P-b(n),b(n)) for i in range(n+1)]
    far=[H(t(n+2),b(n+2)-(n-i)*d)-alone(t(n+2),P-t(n+2)) for i in range(n+1)]
    need(C(t(n+1))>=H(t(n+2),b(n)),"displaced cut")
    for i in (n,n+2):need(C(t(i))==H(t(i),b(i)),"antipodes")
    E=C(t(n))-2*C(t(n+1))+C(t(n+2))
    need(0<=E<=near[-1]+far[-1],"two directions")
    need(near[-1]!=far[-1],"asymmetric mark")
    bound=Q(1)
    checked=0
    for k in range(n):
        F=K[P//2-(k+1)*d]
        A=K[d]
        L=K[P//2+k*d]
        table={(h,i,j):Q(F[h][i]*A[i][j]*L[j][h],Z)
               for h,i,j in product(idx,repeat=3)}
        need(sum(table.values())==1,'circle mass')
        # Direct I(X:Y | D) from three full slices.
        total=0.
        for h in idx:
            m=[[table[h,i,j] for j in idx] for i in idx]
            u=list(map(sum,m));v=list(map(sum,zip(*m)));w0=sum(u)
            total+=fsum(float(m[i][j])*log(float(m[i][j]*w0/u[i]/v[j]))
                        for i,j in product(idx,repeat=2))
        chain=0.
        data=[defaultdict(Q) for _ in range(3)]
        max_t=[Q(0)]*3
        for i,j in product(range(2),repeat=2):
            local=defaultdict(lambda:[Q(0)]*4)
            for (h,x,y),mass in table.items():
                a=bits[x]
                b_rev=bits[y][::-1]
                local[h,a[:i],b_rev[:j]][2*a[i]+b_rev[j]]+=mass
            for z in local.values():
                scores,I=swap(z)
                chain+=float(sum(z))*I
                for val,p0 in scores.items():
                    data[i+j][val]+=sum(z)*p0
                    max_t[i+j]=max(max_t[i+j],val)
                checked+=1
        close(total,chain)
        need(sum(float(x*x*p0) for v in data for x,p0 in v.items())<=4*total+1e-12,'entropy')
        allocation(data)
        tstar=Q(0)
        for z in max_t:tstar=(tstar+z)/(1+tstar*z)
        need(0<tstar<1,'strict rate')
        a=n-k
        for seq in (near,far):
            need(0<=seq[a]<=tstar**2*seq[a-1],"same three-strip rate")
        bound*=tstar**2
    need(E<=bound*(near[0]+far[0]),'final inequality')
    print('Order-two Wilson transfer entries',test,'prefix tables',checked)
    print('Two-direction final predictions',float(near[-1]),float(far[-1]))
    print('Thermal second difference',float(E),'product bound',float(bound*(near[0]+far[0])))
    print('Three conditional mutual informations and 15 response allocations checked')

def quadrature(n):
    # SU(2) with central predicted matrices plus or minus identity.
    # The normalized real trace has Haar density 2 sqrt(1-x*x)/pi.
    k=2.75
    nodes=[(cos(pi*i/(n+1)),2*sin(pi*i/(n+1))**2/(n+1)) for i in range(1,n+1)]
    close(sum(w for _,w in nodes),1)
    if n>1:close(sum(w*x*x for x,w in nodes),.25)
    weights=(27,4,1,18)
    prior=list(zip(weights,product((-1,1),repeat=2)))
    val=normal=0.
    for (x,w),(y,v) in product(nodes,repeat=2):
        m=[(p*exp(k*(a*x+b*y)),a,b) for p,(a,b) in prior]
        den=fsum(t for t,a,b in m)
        num=fsum(t*(2*a+b)/3 for t,a,b in m)
        val+=w*v*num*num/den
        normal+=w*v*den
    return val/normal

def flow():
    exact=quadrature(192)
    errors=[abs(quadrature(n)-exact) for n in [3,6,12,24,48,96]]
    need(errors[0]>1e-4 and errors[3]<1e-7 and errors[-1]<1e-11,'SU(2) quadrature')
    print('SU(2) posterior quadrature, floating point deviations', [format(x,'.3g') for x in errors])
    for m in (8,128,2048):
        e=Q(1,m*m)
        a=(1-e)**2
        c=e*e
        val=(a-c)/(a+c)
        need(m*(a+c)*val*val/2<=m,'quadratic')
        need(m*(a+c)*max(val-Q(1,2),0)/2>=m*Q(1,10),'nonvanishing excess')
    print('Independent noisy signs obey the extensive bound and defeat a fixed response budget.')

if __name__=='__main__':
    wilson()
    flow()

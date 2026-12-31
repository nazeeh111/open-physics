"""Arithmetic challenges to the strip and patch arguments of collars.tex.

All comparisons use integers, exact fractions or enclosing rational intervals.
The noisy strip example has an indefinite reflection matrix although the
underlying chain is reflection positive. No continuum inference is made.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod

def need(ok,msg):
    if not ok: raise ArithmeticError(msg)

def dot(a,b): return sum(x*y for x,y in zip(a,b,strict=True))
signs=(-1,1)
P=464
half=4
step=16
n=4
first=16
far=P//2-(first+n*step)
rho=Q(1,2)
beta=Q(1,2)
def corr(t):return (rho**t+rho**(P-t))/(1+rho**P)
def kernel(t,x,y):
    # Common denominator 2**(t+1) omitted.
    need(t>0,"gap")
    return 2**t+x*y

def interval(data):
    # Average of conditional mean squares using a rigorous enclosure.
    den=sum(a+b for a,b in data)
    scale=2**512
    total=0
    for a,b in data:
        need(a>0 and b>0,"support")
        total+=(a-b)**2*scale//(a+b)
    return Q(total,den*scale),Q(total+len(data),den*scale)

def exact_prediction(B,T):
    # Nearest two known signs. All remaining observations are outside
    # the open arc containing time 0 and therefore give no information.
    weights=[]
    for a,b in product(signs,repeat=2):
        weights.append([kernel(B,a,x)*kernel(T,x,b)*kernel(P-B-T,b,a) for x in signs])
    return sum(Q((u-v)**2,u+v) for u,v in weights)/sum(u+v for u,v in weights)

def arm(dist):
    # Known signs a,b,c at distances dist,dist+2,dist+3 from zero.
    # Hidden p,q at distances dist-1,dist-2. Only the two boundary
    # emissions u,v on this side use a hidden spin.
    tab=[]
    for a,b,c,u,v in product(signs,repeat=5):
        pre=kernel(1,c,b)*kernel(2,b,a)
        weights=[]
        for x in signs:
            w=sum(kernel(1,a,p)*kernel(1,p,q)*(4+u*(c+p))*(4+v*(b+q))
                  *kernel(dist-2,q,x) for p,q in product(signs,repeat=2))
            weights.append(pre*w)
        tab.append((c,weights))
    return tab

def emitted(B,T):
    left,right=arm(B),arm(T)
    weights=[]
    for (a,w),(b,v) in product(left,right):
        k=kernel(P-B-T-6,b,a)
        weights.append([k*x*y for x,y in zip(w,v,strict=True)])
    # The eleven retained transition factors have total time P, plus
    # four binary emissions with denominator eight.
    need(sum(x+y for x,y in weights)==(2**P+1)*2**(11+12),"circle trace")
    return interval(weights)

def strips():
    # Signed fine mark X_0. Coarse observations include the exact sign
    # and independent signs given all X, with means (X[t-2]+X[t+2])/4.
    a=corr(2)
    b=beta*(1+corr(4))/2
    c=beta**2*(3*corr(2)+corr(6))/4
    need(a*c-b*b<0,"coarse reflection should fail")
    print("Coarse 2 by 2 reflection determinant",round(float(a*c-b*b),11))
    H=[]
    for i in range(n+3):
        t=first+i*step
        B,T=far-half,t-half
        lo,hi=emitted(B,T)
        need(0<exact_prediction(B,T)<lo<hi<exact_prediction(B-2,T-2),"strip inclusion")
        H.append((lo,hi))
    def C(i):return corr(2*(first+i*step))
    need(C(n)<H[n][0] and H[n+2][1]<C(n+1),"different reflection cuts")
    need(H[n][0]>C(n)*10,"coarse prediction cannot be identified with fine reflection")
    gap=step-2*(half+2)
    p=Q(1,10)
    r=p/(1-p)
    need(rho**(2*gap)<p,"strict four-strip coefficient")
    # After conditioning the end records, dependence between enlarged
    # middle records passes through the two signs next to the intervening
    # open gap. Test arbitrary positive single-sign endpoint weights.
    vals=(1,2,9,10**9)
    for x,y,z,w in product(vals,repeat=4):
        a,b,c,d=[u*kernel(gap,i,j)*v for (i,u),(j,v) in product(zip(signs,(x,y)),zip(signs,(z,w)))]
        q=Q((a*d-b*c)**2,(a+b)*(c+d)*(a+c)*(b+d))
        need(q<=rho**(2*gap),"binary conditional coefficient")
    U=[(a-d,b-c) for (a,b),(c,d) in zip(H,H[1:])]
    for i in range(1,n+2):
        need(0<U[i][0]<=U[i][1]<=r*U[i-1][0],"strip recurrence")
    for i in range(1,n+1):
        need(H[i][1]-corr(far)**2<=p*(H[i-1][0]-corr(far)**2),"three strip scale check")
    need(C(n)-C(n+1)<=U[n][0]+U[n+1][0],"raw end loss")
    print("Noisy endpoint tables",len(H)*1024,"enclosed at 512 bits")
    print("Conditional bridges",len(vals)**4,"pointwise comparisons, two reflection cuts verified")

def sdp():
    u=[Q(1,3)]*3
    for t in (Q(0),Q(3,5),Q(1)):
        for p in (Q(1,4),Q(9,25),Q(2,5)):
            J=[[t*a*(i==j)+(1-t)*a*b for j,b in enumerate(u)] for i,a in enumerate(u)]
            B=[[sum(r[k]*s[k]/u[k] for k in range(3))-(1-p)*u[i]*u[j]-p*u[i]*(i==j)
                for j,s in enumerate(J)] for i,r in enumerate(J)]
            need(all(B[i][j]==(t*t-p)*(u[i]*(i==j)-u[i]*u[j])
                     for i,j in product(range(3),repeat=2)),"regression matrix")
            opt=max(Q(0),t*t-p)
            # The positive case is convex on the cube. In the negative
            # case the maximum occurs at a constant function.
            delta=max(dot(f,[dot(r,f) for r in B]) for f in product(signs,repeat=3))
            need(delta==opt*Q(8,9),"scalar optimum")
            slack=[[opt*u[i]*(i==j)-B[i][j] for j in range(3)] for i in range(3)]
            # Gram matrix of three unit vectors summing to zero, or zero.
            X=[[(Q(1) if i==j else Q(-1,2))*int(opt>0) for j in range(3)] for i in range(3)]
            need(sum(dot(a,b) for a,b in zip(X,B))==opt,"dual optimum")
            for f in product((-1,0,1),repeat=3):
                need(dot(f,[dot(r,f) for r in slack])>=0,"diagonal feasibility")
            if opt>0:need(slack==[[opt*ui*uj for uj in u] for ui in u],"primal rank one")
    print("Nine symmetric programs. Positive scalar to diagonal optimum ratio is 8/9.")

def patches():
    offsets=list(product((-1,0,1),repeat=4))
    need(len(offsets)-1==80 and sum(sum(map(abs,y)) for y in offsets)==216,"incidence")
    for s in (2,3,5,8192):
        loss=sum(1-prod(1-Q(abs(i),s) for i in x) for x in offsets)
        need(loss<=Q(216,s),"overlap")
        if s<10:
            cubes=set(product(range(s),repeat=4))
            for x in offsets:
                count=sum(tuple(a+b for a,b in zip(u,x)) in cubes for u in cubes)
                need(count==prod(s-abs(a) for a in x),"patch translate count")
    need(Q(1,256)<Q(1,32)-Q(216,8192),"example constant")
    # With floor-rounded centers, verify star coverage, separation and
    # disjointness of the time layers at several nonintegral strides.
    for length,N in [(682,10),(1185,16),(3150,34)]:
        stride=Q(length,N)
        centers=[i*length//N for i in range(N)]
        def dist(i,j):return min((i-j)%length,(j-i)%length)
        for site in range(length):
            need(min(dist(site,c) for c in centers)+1<3*stride/4,"star")
        for i,j in product(range(N),repeat=2):
            if min((i-j)%N,(j-i)%N)>=2:
                need(dist(centers[i],centers[j])>3*stride/2+8,"separation")
    print("Patch overlap constants, rounded centers and physical margins verified")

if __name__=="__main__":
    strips()
    sdp()
    patches()


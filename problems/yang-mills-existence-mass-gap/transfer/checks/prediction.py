"""Independent finite checks of prediction.tex. Python 3.11+ for Decimal.ln.

A Wilson transfer with the order-two group on a 2 by 1 by 1 spatial torus
is integrated explicitly over its temporal links. Its independent factors
then give a feasible enumeration of the whole nested-boundary law. Use
integers before normalization, with high-precision decimals for log and
square-root diagnostics. Deliberate false tests must also be rejected.
"""
from decimal import Decimal as R, localcontext
from itertools import product
from collections import defaultdict
import json

def check(b,why):
    if not b: raise ArithmeticError(why)

def near(a,b,why):
    check(abs(a-b) < R("1e-55") * max(R(1),abs(a),abs(b)),(why,str(a),str(b)))

def matmul(a,b):
    return [[sum(u*v for u,v in zip(x,y)) for y in zip(*b)] for x in a]

def matrix_pow(a,n):
    r=[[int(i==j) for j in range(len(a))] for i in range(len(a))]
    while n:
        if n%2: r=matmul(r,a)
        a=matmul(a,a)
        n//=2
    return r

def trace(a):
    return sum(row[i] for i,row in enumerate(a))

def factor():
    # Wilson exp[-beta (1-u)] with u=+-1, beta=log(2)/2.
    # Each 1-j spatial plaquette occurs twice. A half-slice weight
    # for the j spins is therefore 1 for equal spins and 1/2 otherwise.
    # Scale by 2^4 per two-spin factor to get integer entries.
    xs=list(product((0,1),repeat=2))
    d=lambda x:x[0]^x[1]
    q=[[2**(4-d(x)-d(y)-sum(i^j for i,j in zip(x,y))) for y in xs] for x in xs]
    shift=[xs.index(x[::-1]) for x in xs]
    # Direct check in the original six-link states. Time links t_x
    # couple to the two spatial x-links via t_0 XOR t_1.
    full=list(product((0,1),repeat=6))
    def fullindex(x):
        return (x[0]^x[1],xs.index(x[2:4]),xs.index(x[4:]))
    def plaquette(x,site,i,j):
        # Directions numbered 0,1,2,3 with 3 the temporal one.
        # x contains the two spatial slices and their two time links.
        ii=(site^1) if i==0 else site
        jj=(site^1) if j==0 else site
        return x[0][2*i+site]^x[0][2*j+ii]^x[int(j==3)][2*i+jj]^x[0][2*j+site]
    for x,y in product(full,repeat=2):
        h,b,c=fullindex(x)
        k,e,f=fullindex(y)
        # Distribute one half of each spatial cost to this interval.
        def half(z):
            return sum(plaquette((z,z),v,i,j) for i,j in [(0,1),(0,2),(1,2)]
                       for v in range(2))//2
        cost=half(x)+half(y)
        u=0
        for t in xs:
            ct=cost+sum(plaquette((x+t,y+t),v,i,3) for i in range(3) for v in range(2))
            u+=2**(10-ct)
        # The h factor after summing over the four temporal choices is
        # 2*(1+1/4) or 4*(1/2), with an overall factor of 4 here.
        check(u==q[b][e]*q[c][f]*(10 if h==k else 8),"unreduced Wilson kernel")
    return q,shift,len(full)**2

def nested(K,g,N,d,D):
    check(0<d<D<N//2 and N%2==0,"radii")
    L=range(len(K))
    P={n:matrix_pow(K,n) for n in {N,d,D,2*d,2*D,D-d,N-2*D,N-2*d,N-d,N-D,N//2}}
    for i,j in product(L,repeat=2):
        check(K[i][j]==K[g[i]][g[j]]==K[j][i],"transfer symmetry")
    Z=trace(P[N])
    ratio=R(sum(P[N][g[i]][i] for i in L))/Z
    check(sum(P[N//2][i][j]*P[N//2][g[i]][j] for i,j in product(L,repeat=2))
          ==sum(P[N][g[i]][i] for i in L),"shifted affinity")
    def ell(t):
        return sum(R(P[t][i][j]*P[N-t][i][j])*R(P[t][i][j]).ln()
                   for i,j in product(L,repeat=2))/Z
    entropy=2*ell(d)-ell(2*d)-2*ell(D)+ell(2*D)
    def predict(t):
        return {(x,y):[R(P[t][x][z]*P[t][z][y])/P[2*t][x][y] for z in L]
                 for x,y in product(L,repeat=2)}
    inner,outer=predict(d),predict(D)
    kl=hell=d2=D2=cross=R(0)
    mass=0
    target=defaultdict(R)
    for x,y,z,w in product(L,repeat=4):
        # cyclic order outer-, inner-, inner+, outer+
        numerator=P[D-d][x][y]*P[2*d][y][z]*P[D-d][z][w]*P[N-2*D][w][x]
        mass+=numerator
        prob=R(numerator)/Z
        p,q=inner[y,z],outer[x,w]
        near(sum(p),R(1),"inner")
        near(sum(q),R(1),"outer")
        for j in L:
            target[x,w,j]+=prob*(p[j]-q[j])
            kl+=prob*p[j]*(p[j]/q[j]).ln()
            a,b=p[j].sqrt(),q[j].sqrt()
            hell+=prob*(a-b)**2
            u,v=a-p[g[j]].sqrt(),b-q[g[j]].sqrt()
            d2+=prob*u*u
            D2+=prob*v*v
            cross+=prob*u*v
    check(mass==Z,"four-slice measure")
    for x in target.values(): near(x,R(0),"marginalization")
    near(kl,entropy,"conditional entropy")
    tol=R('1e-55')
    check(0<=hell<=kl+tol,"Hellinger entropy")
    check(d2+D2-2*cross<=4*hell+tol,"translation")
    check(2*(1-ratio)<=D2+tol,"antipodes")
    lam=1-2*cross/(d2+D2)
    check(lam>0 and lam*(1-ratio)<=2*kl+tol,"cost bound")
    return dict(shifted=float(ratio),information=float(kl),hellinger_sq=float(hell),
                inner_sq=float(d2),outer_sq=float(D2),cross=float(cross),lambda_eff=float(lam),
                passes_half=bool(lam>=R(".5")))

def harmonic():
    # One real Fourier mode of a massless-limit scalar of physical mass
    # 1/P has omega P=sqrt(1+4pi^2). Compare a fixed mass.
    pi=R('3.141592653589793238462643383279502884197169399375105820974944')
    def tanh(x):
        y=(-2*x).exp()
        return (1-y)/(1+y)
    def info(c,x,y):return (tanh(c*y)/tanh(c*x)).ln()/2
    c=(1+4*pi*pi).sqrt()
    frac=info(c,R(1)/4,R(3)/8)
    deficit=1-tanh(c/2)
    close=[]
    for P in [24,240,2400,24000,240000]:
        d=(R(P)-2)/(3*P); D=d+R(1)/P
        close.append(float(2*info(c,d,D)/deficit))
    check(frac>0 and deficit>R('0.003') and close[-1]<0.001,"soft mode")
    check(all(a>b for a,b in zip(close,close[1:])),"fixed-width comparison")
    # The shifted quotient of the oscillator also follows from the
    # geometric occupation sum and insertion of (-1)^n.
    z=(-c).exp()
    near(tanh(c/2),sum((-z)**k for k in range(50))/sum(z**k for k in range(50)),
        "oscillator parity")
    return dict(fixed_fraction_information=float(frac),deficit=float(deficit),
                upper_bounds_on_lambda=close)

def main():
    with localcontext() as ctx:
        ctx.prec=82
        K,g,full=factor()
        wilson=nested(K,g,16,4,6)
        ratio=R(sum(matrix_pow(K,16)[g[i]][i] for i in range(4)))/trace(matrix_pow(K,16))
        check(wilson["passes_half"] and ratio<1,"two-spin application")
        # Full shift ratio is squared. The remaining holonomy does not move.
        # Tensor product information adds a positive unshifted factor.
        rest=nested([[10,8],[8,10]],[1,0],16,4,6)
        I=R(str(2*wilson['information']+rest['information']))
        check(1-ratio**2<=4*I,"full shifted estimate")
        # A near-static moving bit gives arbitrarily small relative
        # entropy with almost maximal shifted deficit. The half test
        # must fail. Dropping it cannot be justified by entropy alone.
        obstruction=nested([[10**8,1],[1,10**8]],[1,0],16,4,6)
        check(obstruction["shifted"] < 1e-5 and obstruction['information'] < 1e-9
              and not obstruction["passes_half"],"missing contraction")
        print(json.dumps(dict(precision=ctx.prec,integer_kernel_checks=full,
            spin_factor=wilson,full_deficit=float(1-ratio**2),full_information=float(I),
            near_static_countertest=obstruction,soft_scalar=harmonic()),indent=2,sort_keys=True))

if __name__=='__main__': main()

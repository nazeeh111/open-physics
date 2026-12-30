"""Strict-saving, section 10. Exact rational stress test of finite descent.

Generate a circle Gram matrix from disjoint rational disks with one repeated
physical circle. Work with a finer dyadic matrix as a rational reference, and
a rational perturbed matrix with the manuscript tolerances. All checks
below require exact inequalities. This is a finite interface test. It does
not simulate the asymptotic geometric search at n=16.
"""
from functools import lru_cache
from math import lcm
from fractions import Fraction as R
from itertools import product

n = 16
places = 4 * 300
ridge = R(1, n**200)
N = 9

def need(test, context):
    if not test:
        raise ArithmeticError(context)

def log_int(k, bits):
    """Approximate log(k) from below to within 2^-bits.

    The logarithm is evaluated using integer lower and upper bounds on
    each term of 2 atanh((w-1)/(w+1)), 1<=w<=2.
    """
    e = k.bit_length()-1
    def sum_series(a,b):
        if a==0:return R(0)
        m = bits//3+30
        one = 1 << (bits+32)
        y = a*one//b
        yy = y*y//one
        t = y
        low = 0
        for j in range(m):
            low += (2*t)//(2*j+1)
            t = (t*yy)//one
        # y error <=1, yy error <=1+2/3, t error remains <2.
        # Per summand floor error is <5. The tail is <1 fixed-point unit.
        need(5*m+1 < 2**28, 'log guard')
        return R(low,one)
    need(e<15,'small test integers')
    return e*sum_series(1,3)+sum_series(k-(1<<e), k+(1<<e))


@lru_cache(maxsize=4096)
def integer_row(row):
    d = lcm(*(v.denominator for v in row))
    return tuple(v.numerator*(d//v.denominator) for v in row), d


def exact_dot(a, b):
    u, d = integer_row(tuple(a))
    v, e = integer_row(tuple(b))
    return R(sum(x*y for x, y in zip(u, v, strict=True)), d*e)


product_dot=exact_dot
def plus(*args):
    return tuple(map(sum,zip(*args,strict=True)))
def scaled(x,t):
    return tuple(t*y for y in x)
def minus(x,y):
    return plus(x,scaled(y,-1))
@lru_cache(maxsize=4096)
def act(M,x):
    return tuple(product_dot(r,x) for r in M)
def form(x,M,y):
    return product_dot(x,act(tuple(tuple(r) for r in M),tuple(y)))
def sq(x,M):
    return form(x,M,x)
def inverse(M):
    size=len(M)
    rows=[list(row)+[R(j==i) for j in range(size)] for i,row in enumerate(M)]
    for i in range(size):
        p=rows[i][i]
        need(p>0,'nonpositive pivot')
        rows[i]=[x/p for x in rows[i]]
        for j in range(size):
            if i==j:continue
            rows[j]=list(minus(rows[j],scaled(rows[i],rows[j][i])))
    return tuple(tuple(r[size:]) for r in rows)

# Site centers in units of 1/8. All radii equal 2^(-8). Entries 3 and 5
# share one circle, with independent loads. Sites 3,4 form one contact.
points=[(-8,0),(-5,0),(1,0),(2,1),(3,1),(2,1),(-7,1),(-6,1),(0,56)]
penalty=[0,0,0,3,R(3,2),1,6,6,6]
def matrix():
    coarse=[]
    fine=[]
    l2=log_int(2,places+320)
    for i,(x,y) in enumerate(points):
        row=[]
        approx=[]
        for j,(u,v) in enumerate(points):
            delta=(x-u)**2+(y-v)**2
            if delta==0:g=8*l2
            else:
                need(delta>=1,'disk overlap')
                g=3*l2-log_int(delta,places+320)/2
            if i==j:g+=penalty[i]
            # The log scheme has absolute error < 2^(-places-316)
            # on these constants. The second quantization adds <=1/4 ulp.
            z=R(g*(1<<(places+2))//1,1<<(places+2))
            need(abs(z-g)<R(1,n**300),'entry')
            row.append(g)
            approx.append(z+(ridge if i==j else 0))
        fine.append(tuple(row))
        coarse.append(tuple(approx))
    return tuple(fine),tuple(coarse)

unit=[tuple(R(j==i) for j in range(N)) for i in range(N)]
B=tuple(minus(unit[j],unit[-1]) for j in range(N-1))
G=(minus(unit[3],unit[5]),minus(unit[4],unit[5]))
end=minus(unit[6],unit[7])
D=G+(end,)
contact=unit[:3]+[scaled(plus(unit[3],scaled(unit[4],2)),R(1,3))]+unit[5:]

def projector(M,A):
    hess=tuple(tuple(form(x,M,y) for y in A) for x in A)
    inv=inverse(hess)
    def proj(x):
        z=act(inv,tuple(form(y,M,x) for y in A))
        return plus(*(scaled(a,v) for a,v in zip(A,z,strict=True)))
    return proj

Q,H=matrix()
for M in (Q,H):
    # LDL^T pivot signs for the zero-total subspace.
    inverse([[form(x,M,y) for y in B] for x in B])
toGrid=projector(Q,G)
toFree=projector(H,D)
def minimize(s):
    x=minus(s,toFree(s))
    need(sum(x)==0,'balance')
    need(all(form(d,H,x)==0 for d in D),'stationarity')
    need(x[:3]==s[:3] and sum(x[3:6])==sum(s[3:6]) and sum(x[6:8])==sum(s[6:8]),'state')
    return x,sq(x,H)

def trial(p,signs):
    # Start with bounded nonintegral class residues and reference total.
    load=tuple(2*(s-u) for u,s in zip(p,signs))
    s=load+(R(1,7),0,0,-R(1,7),0,-sum(load))
    need(s[-1].denominator==1 and s[-1]%2==0,'reference residue')
    steps=0
    while True:
        x,f=minimize(s)
        need(f>=0 and f<n**20,'objective')
        upper=[i for i in range(len(contact)) if i>=3 or x[i]<0]
        lower=[i for i in range(len(contact)) if i>=3 or x[i]>0]
        blocked=[]
        options=[]
        for i,j in product(upper,lower):
            w=minus(contact[i],contact[j])
            next_s=plus(s,scaled(w,2))
            z,g=minimize(next_s)
            if g<=f-1:options.append((g,next_s))
            else:blocked.append((i,j,w,g))
        if not options:break
        s=min(options)[1]
        steps+=1
        need(steps<=100,'unexpected loop')
    V=[-form(x,Q,u) for u in contact]
    VV=[-form(x,H,u) for u in contact]
    count=0
    for i,j,w,g in blocked:
        for a in (-1,0,1):
            t=plus(w,scaled(end,a))
            p=toGrid(t)
            v=minus(t,p)
            cand=plus(x,scaled(v,2))
            need(sq(cand,H)>=g>f-1,'candidate feasibility')
            need(all(form(v,Q,z)==0 for z in G),'grid orthogonality')
            need(sq(v,Q)==sq(t,Q)-sq(p,Q),'projection norm')
            need(form(x,H,v)==-VV[i]+VV[j],'linear term')
            need(abs(form(x,Q,p))<R(1,n**180),'orthogonality perturbation')
            need(abs(sq(cand,H)-sq(cand,Q))<R(1,n**175),'matrix transfer')
            need(V[i]-V[j]<sq(v,Q)+R(1,4)+R(1,n**155),'exchange inequality')
            count+=1
    return steps,count,max(R(u).denominator.bit_length() for u in x)

if __name__=='__main__':
    results=[]
    for p in ((R(1,3),R(1,3),R(1,3)),(R(1,2**260),R(1,2),R(1,2)-R(1,2**260))):
        for s in ((0,0,0),(1,1,1),(1,0,1),(0,1,0)):
            ans=trial(p,s)
            print('minimum target bits',min(p).denominator.bit_length(),'signs',s,'steps, comparisons, max denominator bits',ans)
            results.append(ans)
    print('Passed',sum(u[1] for u in results),'direct and joined-edge comparisons over',len(results),'starts.')

"""Exact Bell columns and weighted Schur checks for the reflection family.

Run python3 -IB physical.py. Only the standard library is used.
"""
from fractions import Fraction as Q
from itertools import product
from math import lcm, gcd


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def physical(a,b,c):
    """Normals (a,-b,-c,0), (a,-c,-b,0). Column denominator 2*N^2."""
    N=a*a+b*b+c*c
    check(N>0,"nonzero normal")
    normals=((a,-b,-c,0),(a,-c,-b,0))
    def inv(i,bit,k):
        n=normals[i]
        out={}
        for j in range(4):
            h=N*int(j==k)-2*bit*n[k]*n[j]
            if h:
                out[4*bit+j]=h
        return out
    def endpoint(side,r,s,j):
        if side:
            r,s=s,r
        bit=r^s^j
        return 4*bit+2*(bit^r)+(bit^s)
    bits=(0,1)
    cols=[]
    for side in bits:
        for aux,idx in product(bits,range(8)):
            col={}
            for r,s in product(bits,repeat=2):
                y=endpoint(side,r,s,aux)
                left,right=(idx,y) if side else (y,idx)
                col[r,s,left,right]=N*N
            cols.append(col)
    for i,j,k in product(bits,range(4),range(4)):
        col={}
        for r,s in product(bits,repeat=2):
            aa,bb=(s,r) if i else (r,s)
            for u,h in inv(i,aa,j).items():
                for z,g in inv(i,bb,k).items():
                    col[r,s,u,z]=h*g
        cols.append(col)
    den=4*N**4
    M=[[sum(v*col.get(k,0) for k,v in row.items()) for col in cols]
       for row in cols]
    for i,j in product(range(64),repeat=2):
        if i//16==j//16:
            check(M[i][j]==den*(i==j),"physical isometries")
    return M,den


def sign(M,den,weights,target):
    """Check w diag(1/p)−Gram by exact symmetric elimination."""
    D=lcm(*weights)
    L=target.numerator*den*sum(weights)
    R=target.denominator*D
    A=[[L*(D//weights[i//16])*(i==j)-R*v for j,v in enumerate(row)]
       for i,row in enumerate(M)]
    for k in range(64):
        pivot=A[k][k]
        if pivot<0:
            return -1
        if pivot==0:
            if any(A[k][j] for j in range(k+1,64)):
                return -1
            raise ArithmeticError("isolated zero pivot")
        for i in range(k+1,64):
            if not A[i][k]:
                continue
            h=A[i][k]
            for j in range(k+1,64):
                A[i][j]=pivot*A[i][j]-h*A[k][j]
            div=gcd(*A[i][k+1:]) or 1
            for j in range(k+1,64):
                A[i][j]//=div
    return 1


def family(weights,W):
    a,b,x,y=(4*W*sum(weights)/p-4 for p in weights)
    if min(a,b,x,y)<=0 or a*b<=1:
        return -1
    u=4*(a+b+2)/(a*b-1)
    i,j=x-u-2/y,y-u-2/x
    return i*j-(1+u)**2 if min(i,j)>0 else -1


def reuse(weights,W):
    a,b,x,y=(4*W*sum(weights)/p-4 for p in weights)
    k=x*y-4
    if min(a,b,x,y)<=0 or k<=0:
        return -1
    A=x+y+2
    h=4*A/k
    if min(a,b)<=h:
        return -1
    t=A*A-3*k
    r=k*k*(a-h)*(b-h)-(k+2*A)**2-4*t
    check(t>0,"discriminant")
    return r*r-16*(k+2*A)**2*t if r>0 else -1


def witness():
    M,den=physical(4,6,1)
    for wt,lo in [((1,3,3,3),60696741909768),((3,5,9,7),61448303184707),
                  ((1,1,2,2),60900700673080)]:
        a,b=Q(lo,10**14),Q(lo+1,10**14)
        check(sign(M,den,wt,a)==-1 and sign(M,den,wt,b)==1,"physical bracket")
        check(family(wt,a)>0 and reuse(wt,a)>0,"strict improvement")
        print(wt,"physical score in",lo,lo+1,"units of 10^-14")
    cyc,h=physical(1,1,0)
    rep,d=physical(1,1,1)
    for wt,f,r in [((1,1,1,1),57481515620563,57019410160110),
                   ((1,3,3,3),60562621181251,60645147022898),
                   ((3,5,9,7),61237995739811,61438605499052),
                   ((1,1,2,2),60685095606583,60840721950568)]:
        for M,den,n,formula in [(cyc,h,f,family),(rep,d,r,reuse)]:
            a,b=Q(n,10**14),Q(n+1,10**14)
            check(formula(wt,a)<0<formula(wt,b),"reference bracket")
            check(sign(M,den,wt,a)<0<sign(M,den,wt,b),"reference physical gates")
    print("Full physical Grams at both reference decoders agree.")


def pars(x,z):
 R=x+z
 h=z-x
 A=2+R*R
 B=A+h*h
 C=A+h*(2-R)
 D=A*(2+R+h)
 k=(A-h*h)/B
 p=(1+R)**2/A
 a=C*C/(4*A*B)
 b=(D+h*C)**2/(4*A*B*B)
 d=(D-h*C)**2/(4*A*B*B)
 e=h*h*(1+R)**2/(2*A*B)
 return k,p,a,b,d,e
def det(x,z,s,which):
 k,p,a,b,d,e=pars(x,z)
 j=s+2-4*k*k
 L=s+2*k
 D=s-2
 c,g=(2*s,s+1) if which=="F" else (7*s+10,4*(s+2))
 v=(c-g*b)*j-d*D*g
 return (c-g*p)*(v*L-e*D*j*g)-a*D*v*g
def pol(vals):
 from math import factorial
 y=vals.copy()
 p=[Q(1)]
 o=[Q(0)]*len(y)
 for j in range(len(vals)):
  for i,t in enumerate(p):o[i]+=y[0]*t/factorial(j)
  p=[a-j*b for a,b in zip([0]+p,p+[0])]
  y=[y[i+1]-y[i] for i in range(len(y)-1)]
 from math import lcm,gcd
 den=lcm(*(i.denominator for i in o))
 zz=[int(i*den) for i in o]
 m=gcd(*zz)
 return [v//m for v in zz] if m else zz

def threshold():
    # Arrays are in increasing powers of y=s−2. Degree at most four.
    cases=[("1/2","3/2","R",[0,0,-6624,-8565,-1421]),
           ("1/2","3/2","F",[-313344,-79968,27113,40634,8477]),
           ("-1/25","129/100","F",[-5678062735078125000,-3331381368799387500,
                 -462053115635252443,621753291527342048,135899544447826295])]
    for a,b,c,expected in cases:
        x,z=Q(a),Q(b)
        actual=pol([det(x,z,2+y,c) for y in range(5)])
        check(actual==expected,"determinant coefficients")
        print("Normal",1,-z,-x,0,"vs",c,actual)
    check(det(Q(".5"),Q("1.5"),Q("3.86"),"F")<0,"first gate")
    check(Q("3.86")**2>Q("3.86")+10,"cycle wins at transition")
    lo=Q("4.61954531286")
    hi=Q("4.61954531287")
    check(det(Q("-.04"),Q("1.29"),lo,"F")<0
          <det(Q("-.04"),Q("1.29"),hi,"F"),"second gate")
    def p(s):
        e=1+16*s/((s+1)*(s-2))
        return (s+4)/(2*(s+e+8))
    check(Q(".23120394309")<p(lo)<p(hi)<Q(".23120394310"),"paired range")
    print("Strict paired improvement up to p=.23120394309 inclusive.")


if __name__=="__main__":
    witness()
    threshold()

"""Exact controls for the obstruction proof. Run python3 -BSO coordinate.py."""
from fractions import Fraction as F
from itertools import product


def need(cond,reason):
    if not cond: raise ArithmeticError(reason)


e=F(1,100000); d=F(1,1000)
low=1-e; high=1+e
u=F(".000001")
need(4*low>=F("3.9999") and (4+2*d*d)*high<=F("4.0001"),"endpoint traces")
need(high/F("3.9999")<=1 and high/(1-u)<=2,"minor diagonals")
need(2*F("4.0001")<9,"off-diagonal and determinant")
need(F(".0001")+2*u+3*d<=F(".004"),"reference norm")
need(2*low/F("4.008")>F(".49") and 2*high*(1+u)/F("3.992")<F(".51"),"middle trace")
need(low-3*u>F(".9999") and high*(1+u)/(1-u)<F("1.0001"),"middle low diagonals")
need(high/F(".49")<3 and high*2*(1+u)*3<7,"middle determinant")
need(F(".9999")**2-7*u>F(".9998")**2,"positive normalization")
need((F(".49")*F(".9999")-high*u)/(2*F("1.0001"))>F(".24"),"middle coefficient")
need(F("2.5")*F("4.25")*e<F(".0002"),"high trace defect")
need(F(".0002")*(1+u)/(1-2*u)<F(".00021"),"high inverse diagonals")
need((F(".0002")+F(".51")*F(".00021"))/F(".48")<F(".00065"),"high inverse off-diagonal")
need(F(".00065")+F(".00021")<F(".001"),"error norm")
need(F(".001") + F(".004")+F(".25")*(F(".004")+F(".001"))+2*u<F(".007"),"high norm")
need(1-9*F(".007")-F(".007")**2>F(".96")**2,"high determinant")
need(F(".96")*(2-F(".004"))>1+F(".048")+15*d,"terminal inequality")
need(F(1,1)/(1-2*F(1,10**6))-1<e,"exponential control")
def mv(B,v):
    return tuple(sum(a*b for a,b in zip(row,v)) for row in B)
def det(B):
    return B[0][0]*B[1][1]-B[0][1]*B[1][0]
def dot(u,v):
    return sum(a*b for a,b in zip(u,v))
def cong(B,G):
    cols=list(zip(*G))
    return [[dot(l,mv(B,r)) for r in cols]for l in cols]
def matrix(t,c,s):
    return [[1/s,-t/s],[-t/s,(t*t+c*c)/s]]
def ratio(B,C,v):
    return (det(B)*dot(v,mv(C,v))**2,
            det((mv(B,v),mv(C,v)))**2,det(C)*dot(v,mv(B,v))**2)
n=0
for G in [[[1,2],[2,1]],[[1,-1],[0,1]],[[F(1,10**10),0],[0,10**10]]]:
    w=(G[1][1],-G[1][0])
    for i,j in product([F(-1),F(0),F(7,3)],repeat=2):
        for p,q in product([F(0),F(1,10000),F(1)],repeat=2):
            B=matrix(i,p,F(5)); C=matrix(j,q,F(11))
            r=ratio(B,C,(1,0))
            u0=ratio(cong(B,G),cong(C,G),w)
            need(tuple(a*det(G)**6 for a in r)==u0,"homogeneous congruence")
            n+=1
print("Scalar margins passed and squared homogeneous comparisons",n)

"""Finite exact optimizations on near-best rational Gaussian responses."""
from argparse import ArgumentParser
from copy import deepcopy
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
from check import root_list, insist, load
from peak_check import audit
from negative import reject
from poly import save
from report import as_csv,decimal

CASES = (12,24,36,48,60,72)
LARGE = (96,120)


def arc_layer(f,m,tau,bits):
    """Symmetric initial guesses from the Szego arc, then fixed-point Newton.

    The phase correction is only a proposal. The exact disjoint disk test
    decides whether the list identifies all roots of this polynomial.
    """
    from cmath import log,rect
    from math import acos,exp,isqrt,pi,sin
    from roots import refine
    centers=[]
    for j in range(m//2):
        angle=(2*j+1)*pi/m
        lo,hi=0.,1.279
        for _ in range(55):
            t=(lo+hi)/2
            r=exp(t)
            phi=acos(min(1.,r*(t-1)))
            if phi+sin(phi)/r>angle:
                lo=t
            else:
                hi=t
        z=rect(1/r,phi)
        # Solve the leading log equation with an approximate mean node.
        for _ in range(5):
            k=log(1+1/z)+float(tau)/2*(1+1/z)
            z-=((log(z)+z+1-1j*angle)-(log(2*pi*m)/2+k)/m)/(1+1/z)
        guard=18
        a,b=refine(f[::2],z*m/float(tau),bits+guard)
        base=1<<(bits+guard)
        radius=isqrt(a*a+b*b)
        def component(v):
            return (isqrt((radius+v)*base//2)+(1<<(guard-1)))>>guard
        x,y=component(a),component(-a)
        insist(x>0 and y>0,"undetermined quadrant")
        centers.extend([[x,y,16*m],[-x,y,16*m]])
    return sorted(centers)


def construct(m):
    from poly import to_cheb,from_cheb,primitive
    n=m//2
    tau=Q(1,16)
    c=to_cheb([(-tau)**(j//2)/factorial(j//2) if j%2==0 else Q(0)
               for j in range(2*(2*m+4)+1)])
    p=from_cheb(c[:2*m+1])
    f=primitive(p)
    bits=110
    roots=[dict(f=f,multiplicity=1,precision=bits,upper=arc_layer(f,m,tau,bits))]
    pts=root_list(p,roots)

    def ratio(i):
        x,y,_=pts[i]
        return ((abs(x)+1)**2+y*y)/((abs(x)-1)**2+y*y)
    def curvature(i):
        x,y,_=pts[i]
        return (x*x-y*y)/(x*x+y*y)**2

    key=sorted(range(n),key=ratio,reverse=True)
    def pair(i):
        return [i,m-1-i]
    rows3=[]
    for j in range(n//3):
        trip=[m-1-key[n//3-j-1],key[n//3+j],key[n-j-1]]
        rows3.extend([trip,[m-1-i for i in trip]])
    order=sorted(range(n),key=curvature)
    rows4=[pair(i)+pair(j) for i,j in zip(order[:n//2],order[::-1])]
    return dict(roots=roots,bins={"1":[[i] for i in range(m)],"2":[pair(i) for i in key],
                                 "3":rows3,"4":rows4})


def negative_tests(proof):
    a=deepcopy(proof)
    a["roots"][0]["upper"][0][0]+=1<<60
    reject(lambda:audit(12,a),"uncertified disk radius")
    a=deepcopy(proof)
    a["bins"]["3"]=[list(range(i,i+3)) for i in range(0,12,3)]
    reject(lambda:audit(12,a),"endpoint optimality")
    a=deepcopy(proof)
    pair=a["bins"]["2"]
    pair[0][1],pair[1][1]=pair[1][1],pair[0][1]
    reject(lambda:audit(12,a),"split mirror")
    a=deepcopy(proof)
    a["bins"]["4"][1][0]=True
    reject(lambda:audit(12,a),"bad integer")


def run(root,generate=False,large=False):
    if generate:
        root.mkdir(exist_ok=True,parents=True)
    rows=[]
    for m in (LARGE if large else CASES):
        path=root/(str(m)+".json")
        if generate and not path.exists():
            proof=construct(m)
            audit(m,proof)
            save(path,proof)
        proof=load(path)
        costs,bias,lower=audit(m,proof)
        if m==12:
            negative_tests(proof)
        row=dict(m=m,relative=decimal(bias/lower))
        # Integer power of ten, rounded to the smallest upper power.
        d=0
        while bias*10**(d+1)<=1:
            d+=1
        row["power"]=-d
        for q in range(1,5):
            x,y=costs[q]
            row["lower"+str(q)]=decimal(x,lower=True)
            row["upper"+str(q)]=decimal(y)
        rows.append(row)
        print("Checked",m,[row["upper"+str(q)] for q in range(1,5)],flush=True)
    text=as_csv(rows)
    path=root/("large.csv" if large else "study.csv")
    if generate and not path.exists():
        path.write_text(text)
    insist(path.read_text()==text,"Gaussian optima table changed")
    print("Verified",len(rows)*4,"optima for fixed rational polynomials")


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("--root",type=Path,default=Path(__file__).resolve().parents[1]/"counts"/"peak")
    p.add_argument("--generate",action="store_true")
    p.add_argument("--large",action="store_true")
    options=p.parse_args()
    run(options.root,options.generate,options.large)

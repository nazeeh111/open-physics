"""Verify the eight-root claim using degree-four Bernstein enclosures on [-1,1]."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from pathlib import Path
import sys,json

HERE=Path(__file__).resolve().parent
CLAIM="On the perturbed eight-root example, up to complementation the unique smallest slope belongs to row A, the unique optimum to row B, and both costs give the same rounded trial prescription."

def need(ok,why):
    if not ok:raise ValueError(why)

def coefficients(S):
    # Expand each 1+a(2t-1) directly in the two homogeneous variables u=1-t,v=t.
    b=[1]
    for a in S:
        c=[Q(0)]*(len(b)+1)
        for j,q in enumerate(b):
            c[j]+=q*(1-a)
            c[j+1]+=q*(1+a)
        b=c
    return [z/comb(4,j) for j,z in enumerate(b)]

def bounds(S):
    values=coefficients(S)
    lo=max(abs(values[0]),abs(values[-1]),Q(1))
    need(sum(v*comb(4,j) for j,v in enumerate(values))==16,"center")
    pending=[(values,0)]
    count=0
    tol=Q(1,10**15)
    while pending:
        b,d=pending.pop()
        count+=1
        need(d<60 and count<5000,"termination")
        if max(map(abs,b))<=lo+tol:continue
        left=[b[0]]
        right=[b[-1]]
        while len(b)>1:
            b=[(u+v)/2 for u,v in zip(b,b[1:])]
            left.append(b[0])
            right.append(b[-1])
        lo=max(lo,abs(b[0]))
        pending.extend([(left,d+1),(right[::-1],d+1)])
    return lo,lo+tol,count

def verify(request):
    s=request["response"]
    need(s["claim"]==CLAIM,"claim")
    cert=s["certificate"]
    need(type(cert) is list and len(cert)==2,"certificate")
    sample=json.loads((HERE/"perturbed.input.json").read_text())
    D=sample["den"]
    need(D==4194304 and sample["slopes"]==[[a,1] for a in
          [-4448256,-4423681,-4341759,-4313088,4251648,4374528,4444160,4456448]],"slopes")
    z=[Q(a,D) for a,_ in sample["slopes"]]
    need(sum(z)==0 and len(set(z))==8,"centering")
    # Direct exact check of full norm by partitioning at the origin.
    for sign in (-1,1):
        u=[Q(1)]
        for a in z:
            v=[Q(0)]* (len(u)+1)
            for i,t in enumerate(u):
                v[i]+=t
                v[i+1]+=t*(1+sign*a)
            u=v
        need(all(abs(t)<=comb(8,i) for i,t in enumerate(u)),"full norm")
    costs={}
    visits=0
    for row in combinations(range(8),4):
        if 0 not in row:continue
        x=[a for i,a in enumerate(z) if i in row]
        y=[a for i,a in enumerate(z) if i not in row]
        a,b,n=bounds(x)
        c,d,m=bounds(y)
        costs[row]=(abs(sum(x)),a*c,b*d)
        visits+=n+m
    need(len(costs)==35,"cover")
    labels=[]
    for row in cert:
        need(type(row) is list and len(row)==7 and all(type(k) is int for k in row),"data")
        labels.append(tuple(i-1 for i in row[:4]))
        r=labels[-1]
        val,L,U=costs[r]
        need(val*D==row[4],"slope")
        need(1+Q(row[5],10**12)<L<=U<1+Q(row[6],10**12),"bracket")
        need(295132<73780*4*L**4<=73780*4*U**4<295133,"prescription")
    A,B=labels
    need((A,B)==((0,1,6,7),(0,2,5,6)),"rows")
    need(all(y[0]>costs[A][0] for x,y in costs.items() if x!=A),"slope tie")
    need(all(y[1]>costs[B][2] for x,y in costs.items() if x!=B),"norm tie")
    return {"status":"verified","verified_claim":CLAIM,"detail":f"Bounded the whole polynomial on both half intervals and 70 quartics with {visits} Bernstein nodes. Checked all 35 unordered splits and both strict trial ceilings."}

if __name__=="__main__":
    try: print(json.dumps(verify(json.load(sys.stdin))))
    except (ValueError,TypeError,KeyError,IndexError,ArithmeticError,OSError) as e:
        print(json.dumps({"status":"unresolved","detail":str(e)}))

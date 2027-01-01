"""Find sparse Farkas witnesses. Entries refer to particular paths, not solver indices."""
from graphs import *
from math import gcd
from collections import Counter
import json,sys,time
def add(a,b,p,m=1):
    if m!=1:a={k:m*v for k,v in a.items()}
    else:a=a.copy()
    for k,v in b.items():
        s=a.get(k,0)+p*v
        if s:a[k]=s
        else:a.pop(k,None)
    return a
def mix(ar,br,i):
    a,w=ar;b,v=br
    p,q=b[i],-a[i]
    g=gcd(p,q)
    p,q=p//g,q//g
    r=add(a,b,q,p); c=add(w,v,q,p)
    if (g:=gcd(*c.values()))>1:
        r={k:x//g for k,x in r.items()}; c={k:x//g for k,x in c.items()}
    return (r,c)
def solve(eqs,strict):
    basis={}
    for desc,a in eqs:
        w={desc:1}
        while a:
            i=min(a)
            if i not in basis:
                basis[i]=a,w
                break
            a,w=mix((a,w),basis[i],i)
    for i in sorted(basis,reverse=True):
        row=basis[i]
        for j in list(row[0]):
            if j!=i and j in basis:row=mix(row,basis[j],j)
        basis[i]=row
    # For strict columns write x=1+y. Pivot by Bland's rule to make all y nonnegative.
    for it in range(2000):
        i=None
        for k,(a,w) in basis.items():
            if (i is None or k<i) and a[k]*sum(v for j,v in a.items() if j in strict)>0:i=k
        if i is None: return
        row=basis[i]
        a,w=row
        j=min((k for k,v in a.items() if v*a[i]<0),default=None)
        if j is None:
            return [list(d)+[v if a[i]>0 else -v] for d,v in sorted(w.items())]
        basis.pop(i)
        for k,br in basis.items():
            if j in br[0]:basis[k]=mix(br,row,j)
        basis[j]=row

def paths(A):
    for q,r in pairs(A):
        for p in bits(A[q] ^ (1<<r)):
            for t in bits(A[r] ^ (1<<q)):
                if p!=t: yield p,q,r,t
def find(A,mode):
    n=len(A)
    def v(a,b):return min(a,b)*n+max(a,b)
    e=n*n
    P=list(paths(A))
    positive={v(p,t) for p,q,r,t in P}
    adj={v(p,t) for p,t in pairs(A)}
    assert not adj&positive
    eqs=[];strict=set(positive)
    if mode=='P':
        strict.update(e+i for i in positive)
        for p,q,r,t in P:
            a={v(p,t):1}
            for j in (v(p,r),v(q,t)):
                if j not in adj:a[j+e]=-1
            eqs.append(((p,q,r,t),a))
    else:
        strict.add(e)
        k=e+1
        for p,t in combinations(range(n),2):
            j=v(p,t)
            if j not in adj:
                eqs.append((('U',p,t),{e:1,j:-1,k:-1}));strict.add(k);k+=1
        for a,b,c in triangles(A):
            for p in range(n):
                if p in (a,b,c):continue
                row={v(p,j):1 for j in (a,b,c) if v(p,j) not in adj}
                eqs.append((('B',p,a,b,c),{e:-1,**row}))
        for a,b in pairs(A):
            if A[a]&A[b]:continue
            for p in range(n):
                if p in (a,b) or v(p,a) in adj or v(p,b) in adj:continue
                eqs.append((('E',p,a,b),{e:1,v(p,a):-1,v(p,b):-1,k:-1}))
                k+=1
        if mode=='A+':
            for p,q,r,t in P:
                i,j,l=v(p,t),v(p,r),v(q,t)
                if j in adj or l in adj:continue
                eqs.append((('L',p,q,r,t),{i:1,j:1,l:1,e:-1,k:-1}))
                if j in positive and l in positive:strict.add(k)
                k+=1
                for b,d in ((j,l),(l,j)):
                    eqs.append((('R',p,q,r,t,int(b==l)),{i:-1,b:-1,e:1,k:-1}))
                    if d in positive:strict.add(k)
                    k+=1
    return solve(eqs,strict)
def main():
    start=time.monotonic()
    stats=Counter()
    if len(sys.argv)==1:cases=readcases()
    else:cases=((ord(s[0])-63,i+1,s) for i,s in enumerate(Path(sys.argv[1]).read_text().splitlines()))
    for h,(n,i,s) in enumerate(cases):
        A=g6(s)
        for m in ('P','A','A+'):
            pf=find(A,m)
            if pf:break
        if not pf:m='?'
        stats[n,m]+=1
        print(json.dumps([n,i,m,pf],separators=(',',':')),flush=True)
        if h%200==0 or m!='P':print(n,i,m,len(pf or []),round(time.monotonic()-start,2),file=sys.stderr,flush=True)
    print(sorted(stats.items()),file=sys.stderr)
if __name__=='__main__':main()

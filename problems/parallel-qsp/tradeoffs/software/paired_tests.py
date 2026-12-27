"""Small arithmetic checks of the exterior-pair theorem and Clique encoding."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import prod
from check import insist
from paired import solve, spread, load_sum
from negative import reject


def encoding(n,edges,t):
    """Return signed slopes, integer codes, target, available labels and slack."""
    pairs=list(combinations(range(t),2))
    extra=(t+len(pairs))%2
    labels=t+len(pairs)+extra
    r=labels//2
    size=t*n+2*len(edges)*len(pairs)+extra
    m=max(2*r,r*r,r+2,size+1-r)
    h=m-r
    q=2*m+1
    base=4*q*(q+n+1)
    codes=[]
    for j in range(t):
        coef=sum(base**(labels+2*i+p.index(j)) for i,p in enumerate(pairs) if j in p)
        codes.append([base**j+v*coef for v in range(1,n+1)])
    for i in range(len(pairs)):
        unit=base**(labels+2*i)
        codes.append([base**(t+i)+(n-u)*unit+(n-v)*unit*base
                      for edge in edges for u,v in (edge,edge[::-1])])
    if extra:
        codes.append([base**(labels-1)])
    limit=base**(labels+2*len(pairs))
    goal=(base**labels-1)//(base-1)+n*(limit-base**labels)//(base-1)
    low=[b for group in codes for b in group]+[0]
    low.extend(limit+j for j in range(m+r+1-len(low)))
    value=sum(low)
    lam=Q(1,100*q**4*(value+goal+1))
    slopes=[(1+lam*b)/4 for b in low]+[
        (1+Q(1,h)+lam*(Q(value-goal,h)+j-Q(h+1,2)))/4 for j in range(1,h+1)]
    return slopes,codes,low,goal,r


def graphs():
    count=0
    for n in (2,3,4):
        all_edges=list(combinations(range(1,n+1),2))
        for flags in product([False,True],repeat=len(all_edges)):
            edges=[e for e,flag in zip(all_edges,flags) if flag]
            for t in range(2,min(3,n)+1):
                slopes,codes,low,target,r=encoding(n,edges,t)
                q=len(slopes)
                m=q//2
                gap=max(slopes)/min(slopes)-1-Q(1,m)
                insist(len(set(slopes))==q and spread(slopes)==r and
                       Q(1,4)<=min(slopes)<=max(slopes)<=Q(1,2) and
                       gap>0 and gap*gap*m**3<=9, "parameter or spread")
                clique=any(all(e in edges for e in combinations(v,2))
                           for v in combinations(range(1,n+1),t))
                sums={sum(row) for row in product(*codes[:t])}
                encoded=any(target-sum(row) in sums for row in product(*codes[t:]))
                insist(clique==encoded, "digit consistency")
                if encoded:
                    row=next(row for row in product(*codes) if sum(row)==target)
                    both=set(row[:r])
                    indices=[i for i,b in enumerate(low) if b not in row or b in both]
                    indices+=[q+i for i,b in enumerate(low) if b in both]
                    indices+=list(range(q+len(low),2*q))
                    insist(len(set(indices))==len(indices)==q and load_sum(indices,slopes)==0,
                           "incorrect slope witness")
                if n==2 and not edges:
                    insist(solve(slopes,decision=True)["unit"]==clique,"small reduction")
                count+=1
    return count


def equal_cost(k,q,n):
    # Exact dynamic program for the homogeneous sharp bound.
    c=Q(1,q) if q>1 else Q(3,4)
    costs={}
    for size in range(q+1):
        for p in range(size+1):
            x=max(-c,min(c,Q(2*p-size,size) if size else Q(0)))
            costs[p,size-p]=(1+x)**p*(1-x)**(size-p)
    dp={(0,0):1}
    for _ in range(k):
        new={}
        for (p,t),v in dp.items():
            for (i,j),w in costs.items():
                key=(p+i,t+j)
                if max(key)<=n//2 and (key not in new or v*w<new[key]):
                    new[key]=v*w
        dp=new
    exp=max(0,n-k*(q-1)) if q%2 else 0
    insist(dp[n//2,n//2]==costs[(q+1)//2,q//2]**exp, "homogeneous optimum")


def enumeration():
    tested=0
    for q in (3,5,7):
        for slopes in combinations_with_replacement([Q(2,9),Q(3,9),Q(4,9),Q(7,9)],q):
            # Independent integer arithmetic for each oriented unit test.
            mult=[int(c*9) for c in slopes]
            units=mult+[-v for v in mult]
            exact=False
            for row in combinations(range(2*q),q):
                if sum(i<q for i in row)>q//2:
                    exact |= sum(units[i] for i in row)==0
                    tested+=1
            answer=solve(slopes,decision=True)
            insist(exact==answer["unit"], "decision disagrees with exhaustive allocation")
    return tested


def brackets():
    # Independent bounds via the grid minima over every allocation.
    n=0
    for slope in ([4,7,10],[1,3,13],[2,3,6,7,15],[1,4,5,6,9],[2,3,4,12,13]):
        q=len(slope)
        source=[Q(c,16) for c in slope]
        a=solve(source,22)
        z=[Q(v) for v in a["amplitude"]]
        insist(z[0]<=z[1]<=z[0]*(1+Q(1,1<<22)),"precision")
        weights=slope+[-c for c in slope]
        den=64
        best=None
        for rest in combinations(range(1,2*q),q-1):
            ids=(0,)+rest
            first=[weights[i] for i in ids]
            second=[weights[i] for i in range(2*q) if i not in ids]
            def price(v):
                return max(prod(16*den+j*c for c in v) for j in range(-den,den+1))
            value=Q(price(first)*price(second),(16*den)**(2*q))
            best=value if best is None else min(value,best)
        # Bernstein/Markov on both factors for the uniform grid.
        insist(best<=z[1] and z[0]*(1-Q(q*q,2*den))**2<=best,"grid inconsistent")
        n+=1
        insist(list(map(Q,a["squared"]))==[v*v for v in z],"squared convention")
    reject(lambda:solve({"1/4":0,"1/3":False,"7/12":None}),"slope array")
    reject(lambda:solve(["1/5"]*4),"domain")
    reject(lambda:solve(["1/3","4/5","1"]),"domain")
    reject(lambda:solve(["1/3","2/3","1/4"],bits=0),"bits outside")
    return n



def serialization():
    from tempfile import TemporaryDirectory
    from pathlib import Path
    from poly import save
    from check import load
    with TemporaryDirectory() as dst:
        path=Path(dst)/"out.json"
        for q,bits in ((3,24),(15,1024)):
            result=solve(["1/2"]*q,bits)
            save(path,result)
            saved=load(path)
            h=(1+Q(1,q))**(q//2+1)*(1-Q(1,q))**(q//2)
            for key,exact in (("amplitude",h**2),("squared",h**4)):
                lo,hi=map(Q,saved[key])
                insist([lo,hi]==result[key] and lo<=exact<=hi<=lo*(1+Q(1,1<<bits)),
                       "homogeneous round trip")


def local_hardness():
    """Test all two-entry N3DM lists from 1..4 with the correct total."""
    from functools import lru_cache
    def feasible(source,q):
        @lru_cache(None)
        def search(row):
            if not row:
                return True
            # Match the first object with a subset of the rest.
            for chosen in combinations(range(1,len(row)),q-1):
                if row[0]+sum(row[i] for i in chosen):
                    continue
                if search(tuple(row[i] for i in range(1,len(row)) if i not in chosen)):
                    return True
            return False
        return search(tuple(sorted(source)))

    tested=positive=0
    for lists in product(combinations_with_replacement(range(1,5),2),repeat=3):
        full=sum(sum(row) for row in lists)
        if full%2:
            continue
        b=full//2
        yes=any(sum(c)==b for c in product(*lists))
        for q,paired in ((3,False),(4,False),(5,False),(3,True)):
            tags=[(2*q+1)**j for j in range(q-1)]
            tags.append(-sum(tags))
            data=[lists[0],lists[1],tuple(x-b for x in lists[2])]+[(0,0)]*(q-3)
            scale=1+q*max(abs(i) for row in data for i in row)
            h=[a*scale+x for a,row in zip(tags,data) for x in row]
            if paired:
                h=h+[-z for z in h]
            insist(sum(h)==0 and 0 not in h and feasible(h,q)==yes, "matching reduction")
            tested+=1
            positive+=int(yes)
    return tested,positive

if __name__=="__main__":
    serialization()
    print("Amplitude and squared round trips at 24 and 1024 bits",flush=True)
    print("Matching reductions",local_hardness(),flush=True)
    print("Graph encodings",graphs(),flush=True)
    print("Oriented decisions",enumeration(),flush=True)
    print("Product brackets",brackets(),flush=True)
    total=0
    for k,q in product(range(2,6),range(1,8)):
        for n in range(2,k*q+1,2):
            equal_cost(k,q,n)
            total+=1
    print("Homogeneous optima",total)

"""Find the sharp leading budget for finitely many growing axes.

A problem is a JSON object with a list of names, gains w_i*b_i and a symmetric
matrix costs. Use null for an absent edge. Optional overlap gives the finite
positive inner-product magnitudes for breaking ties at equal edge cost.
Set contiguous to true to disallow revisiting an axis.
"""
import heapq,json,math,sys
from itertools import combinations

def solve(names,gains,costs,overlap=None,contiguous=False):
    m=len(names)
    if (not m or len(set(names))!=m or len(gains)!=m or len(costs)!=m
        or any(not math.isfinite(g) or g<=0 for g in gains)
        or any(len(r)!=m for r in costs)):raise ValueError('invalid names, gains or cost matrix')
    for i,j in combinations(range(m),2):
        a=costs[i][j]
        if a!=costs[j][i] or (a is not None and (a<0 or not math.isfinite(a))):
            raise ValueError('costs must be symmetric nonnegative numbers or null')
        if overlap is not None and a is not None:
            if not 0.<overlap[i][j]<=1. or overlap[i][j]!=overlap[j][i]:
                raise ValueError('expected symmetric positive overlaps on edges')
    q=[(0.,0.,1,(i,),1<<i,i) for i in range(m)]
    seen=set();out=[]
    while q:
        price,loss,count,path,mask,i=heapq.heappop(q)
        if (mask,i) in seen:continue
        seen.add((mask,i))
        total=math.fsum(gains[j] for j in range(m) if mask>>j&1)
        out.append(((.5+price)/total,mask.bit_count(),loss,count,path,price,total))
        for j in range(m):
            if i==j or costs[i][j] is None:continue
            if contiguous and mask>>j&1:continue
            key=mask|(1<<j)
            if (key,j) in seen:continue
            cost=math.fsum([price,costs[i][j]])
            add=-math.log(overlap[i][j]) if overlap is not None else 0.
            heapq.heappush(q,(cost,loss+add,count+1,path+(j,),key,j))
    value,_,loss,_,path,price,total=min(out)
    return dict(critical=value,price=price,gain=total,walk=[names[j] for j in path],
                product=None if overlap is None else math.exp(-loss),states=len(seen))

def star(a=0.,contiguous=False):
    s=1./math.sqrt(3.)
    return solve(['x','y','z','v'],[.25]*4,
        [[0,None,None,0],[None,0,None,0],[None,None,0,a],[0,0,a,0]],
        None if a!=0. else [[1,0,0,s],[0,1,0,s],[0,0,1,s],[s,s,s,1]],contiguous)
def two_pairs(a=0.,tilt=None):
    if tilt is not None:
        s=abs(math.sin(tilt));c=abs(math.cos(tilt))
        overlap=[[1,0,c,s],[0,1,s,c],[c,s,1,0],[s,c,0,1]]
    else:overlap=None
    return solve(['0','1','2','3'],[.25]*4,
        [[0,None,0,a],[None,0,a,0],[0,a,0,None],[a,0,None,0]],overlap)
if __name__=='__main__':
    if len(sys.argv)==1:
        result=dict(split=star(),single=star(0.,True),ordered=two_pairs(0.,math.asin(1/math.sqrt(3.))),
                 weakened=two_pairs(.25),decoupled=two_pairs(None))
    else:
        with open(sys.argv[1]) as f:result=solve(**json.load(f))
    print(json.dumps(result,indent=2,allow_nan=False))

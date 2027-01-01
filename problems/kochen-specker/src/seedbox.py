"""Find rational interval split plans for squared direction cosines."""
from itertools import combinations
from functools import lru_cache
from collections import Counter
from graphs import g6,triangles,bits
import json,sys
W=90000000
caps=(0,0,W//9,W//5,W*3113//10000,W*49//100)
def solve(G,depth=7):
    n=len(G);V=range(n)
    T=[sum(1<<v for v in t) for t in triangles(G)]
    @lru_cache(None)
    def short(M,limit):
        F=0
        for v in bits(M):F|=G[v]
        if F&M:return 0
        if not limit:return 100
        opts=0
        for B in T:
            if M&B:continue
            q=B&~F
            if not q:return 1
            if not q&(q-1):opts|=q
        return 1+min((short(M|1<<i,limit-1) for i in bits(opts)),default=100)
    def k(i,j):return n*min(i,j)+max(i,j)
    init=[0]*(n*n);upper=[W]*(n*n)
    for i in V:
        init[k(i,i)]=W
        for j in range(i):
            cost=short((1<<i)|(1<<j),5)
            if cost<6:upper[k(i,j)]=caps[cost]
    trip=[(k(v,a),k(v,b),k(v,c)) for a,b,c in triangles(G) for v in V]
    pair=[];paths=[]
    for i in V:
        for j in bits(G[i]&((1<<i)-1)):
            pair.extend((k(i,v),k(j,v)) for v in V)
            for a in bits(G[i]^(1<<j)):
                for b in bits(G[j]^(1<<i)):
                    if a!=b:paths.append((k(a,b),k(i,b),k(j,a)))
    diag=[k(a,b) for a,b in combinations(V,2)]
    def close(L,H):
        for _ in range(45):
            old=L+H
            for x,y,z in trip:
                a=W-L[x]-L[y]-L[z];b=W-H[x]-H[y]-H[z]
                if a<0 or b>0:return False
                for u in (x,y,z):
                    lo,hi=L[u],H[u];L[u]=max(lo,hi+b);H[u]=min(hi,lo+a)
            for x,y in pair:
                H[x]=min(H[x],W-L[y]);H[y]=min(H[y],W-L[x])
            if any(L[i]>H[i] or L[i]>=W for i in diag):return False
            for x,y,z in paths:
                L[x]=max(L[x],(W-H[y])*(W-H[z])//W)
                H[x]=min(H[x],((W-L[y])*(W-L[z])+W-1)//W)
                if H[x]<=0 or L[x]>H[x] or L[x]>=W:return False
                for i,j in ((y,z),(z,y)):
                    if L[j]>=W:return False
                    H[i]=min(H[i],W-W*L[x]//(W-L[j]))
                    if H[j]<W:L[i]=max(L[i],W+(-W*H[x])//(W-H[j]))
                    if L[i]>H[i] or L[i]>=W:return False
            if old==L+H:break
        return True
    def search(L,H,d):
        if not close(L,H):return []
        if not d:return None
        v=max((j for _,y,z in paths for j in (y,z)),key=lambda j:H[j]-L[j])
        if H[v]-L[v]<2:return None
        a=(H[v]+L[v])//2
        h=H.copy();h[v]=a
        u=search(L.copy(),h,d-1)
        if u is None:return
        L[v]=a
        z=search(L,H,d-1)
        if z is not None:return [*divmod(v,n),a,u,z]
    return search(init,upper,depth)
def main():
    G=open(sys.argv[1]).read().splitlines()
    count=Counter()
    for line in open(sys.argv[2]):
        i,p=json.loads(line)
        if p is not None:tag='P'
        else:
            p=solve(g6(G[i-1]))
            tag='I' if p is not None else '?'
            if p!=[]:print(i,tag,len(str(p)),file=sys.stderr,flush=True)
        print(json.dumps([i,tag,p],separators=(',',':')))
        count[tag]+=1
    print(count,file=sys.stderr,flush=True)
if __name__=='__main__':main()

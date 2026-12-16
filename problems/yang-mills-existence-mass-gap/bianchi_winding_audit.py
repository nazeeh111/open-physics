"""Exact graph controls for the gauge adjustment in the winding estimate."""
from itertools import product


def run(N):
    E=[(u,(u+d)%N,(u+d)//N) for u in range(N) for d in (-2,-1,1,2)]
    paths=[]
    def step(path,winding):
        for x,y,wind in E:
            if x!=path[-1]: continue
            if y==path[0]:
                if winding+wind: paths.append((tuple(path),winding+wind))
            elif y>path[0] and y not in path: step(path+[y],winding+wind)
    for x in range(N):
        step([x],0)
    tests=badcycles=nonzero=0
    for bad in product((0,1),repeat=N):
        def cost(x,y):
            return int(not (bad[x] or bad[y]))
        rm=set()
        for path,W in paths:
            n=len(path)
            assert 2*n>=N*abs(W)
            length=sum(cost(x,y) for x,y in zip(path,path[1:]+path[:1]))
            if 2*length<n:
                assert 4*sum(bad[x] for x in path)>=n
                rm.update(path)
                badcycles+=1
            else:
                assert length*4>=N*abs(W)
        # N h from directed shortest paths with a zero source.
        h=[0]*N
        keep=[q for q in E if q[0] not in rm and q[1] not in rm]
        for _ in range(N):
            for x,y,W in keep:
                h[y]=min(h[y],h[x]+4*cost(x,y)-N*W)
        for x,y,W in keep:
            val=N*W+h[y]-h[x]
            assert abs(val)<=4*cost(x,y)
            nonzero+=int(val!=0)
        tests+=1
    return tests,len(paths),badcycles,nonzero


if __name__=='__main__':
    print('bad sets, simple winding cycles, removed cycle instances, adjusted nonzero edges')
    print('N=8',run(8))
    print('N=9',run(9))

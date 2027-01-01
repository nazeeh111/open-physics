"""Two crossing seams of triangles. Unit squares turn by 30 degrees at a crossing."""
from collections import Counter,defaultdict
import itertools
import numpy as np
from stacks import equal,incidence,stack

H=np.sqrt(3)/2

def patch(m,n):
    """One m by n square patch, a tilted square, and its east and north seams."""
    assert m>0 and n>0
    u=np.array([H,.5])
    v=np.array([-.5,H])
    L=np.array([[m+H,.5],[-.5,n+H]])
    tiles=[]
    def add(label,*corners):
        P=np.array(corners,dtype=float)
        lengths=np.linalg.norm(P-np.roll(P,1,axis=0),axis=1)
        assert np.max(abs(lengths-1))<1e-12
        tiles.append((label,P))
    for i,j in np.ndindex(m,n):
        add('B', (i,j),(i+1,j),(i+1,j+1),(i,j+1))
    p=np.array([m,n])
    add('C',p,p+u,p+u+v,p+v)
    for j in range(n):
        p=np.array([m,j])
        q=np.array([m,j+1])
        add('E',p,p+u,q)
        add('E',p+u,q+u,q)
    for i in range(m):
        p=np.array([i,n])
        q=np.array([i+1,n])
        add('N',p,q,q+v)
        add('N',p,q+v,p+v)
    assert abs(np.linalg.det(L)-(m*n+1+H*(m+n)))<1e-10
    return L,tiles

def decorate(L,tiles,flip=()):
    """Each tile can exchange the two principal layers.
    Opposite choices on either side of an edge suppress its site.
    """
    M=np.linalg.inv(L)
    corners={}
    edges=defaultdict(list)
    X=[]
    names=[]
    def add(x,z,label):
        r=(x@M+1e-12)%1-1e-12
        X.append([*(r@L),z]);names.append(label)
    def key(x):
        return tuple(np.rint(((x@M+1e-8)%1-1e-8)*1e7).astype(int))
    for i,(label,P) in enumerate(tiles):
        center=P.mean(axis=0)
        colors=[]
        for p,q in zip(P,np.roll(P,-1,axis=0)):
            corners[key(p)]=p
            d=q-p
            j=int(round(np.arctan2(d[1],d[0])*6/np.pi))
            h=((j%2==0)^(i in flip))*.5
            colors.append(h)
            x=(p+q)/2
            edges[key(x)].append((x,h,label))
            if len(P)==4:
                add((x+center)/2,.5-h,label+'-in')
        if len(P)==3:
            assert len(set(colors))==1
            add(center,.5-h,label+'-in')
        else:assert colors[0]==colors[2]!=colors[1]==colors[3]
    for r in corners.values():
        add(r,.25,'column')
        add(r,.75,'column')
    for key,values in edges.items():
        assert len(values)==2
        (x,h,u),(_,g,v)=values
        if h==g:add(x,h,''.join(sorted((u,v)))+'-edge')
    n=len(X)
    axes=np.eye(3)
    axes[:2,:2]=L
    scale=(n/np.linalg.det(L))**(1/3)
    return np.array(X)*scale,axes*scale,names

def crossing(m,n,flip=()):
    X,L,names=decorate(*patch(m,n),flip)
    if not flip:assert len(X)==8*(m*n+1)+7*(m+n)
    return X,L,names

def summarize(X,L):
    Y,h=equal(X,L)
    V,F=incidence(X,L,Y)
    types=np.array([len(y[3]) for y in Y])
    faces=Counter(len(f) for *_,f in F)
    nbs=Counter(tuple(sorted((int(types[i]),int(types[j]))))+(len(f),) for i,j,v,f in F)
    d=dict(N=len(X),flat=float(np.mean([y[1] for y in Y])),
           types=list(map(int,types)),cells=dict(sorted(Counter(map(int,types)).items())),
           faces=dict(sorted(faces.items())),interactions={'-'.join(map(str,k)):v for k,v in sorted(nbs.items())},
           min_area=float(min(f[3] for y in Y for f in y[3])),weights=h.tolist(),
           min_edge=min(float(np.linalg.norm(V[i]-V[j]+(s-t)@L))
                        for *_,f in F for (i,s),(j,t) in zip(f,f[1:]+f[:1])))
    return d,(X,L,V,F)

if __name__=='__main__':
    for m,n in [(1,1),(1,2),(2,2),(1,3),(2,3),(3,3)]:
        X,L,names=crossing(m,n)
        d,raw=summarize(X,L)
        print(m,n,d['N'],d['flat'],d['cells'],d['faces'],d['interactions'],d['min_edge'],flush=True)
    control,_=summarize(*stack('ST'))
    print('ST',control['cells'],control['interactions'])

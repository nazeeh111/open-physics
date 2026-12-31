"""Independent rational Crouzeix-Raviart comparison from Jeong v2 enclosure data.
The paper's regularity and geometric enclosures are external inputs.
No author software is imported or executed.
"""
from fractions import Fraction as Q
import json,sys,hashlib
from pathlib import Path
from itertools import combinations,product
from collections import Counter
BASE=Path(__file__).resolve().parents[1]
PIN='1a70abe424ed1fc6c62d67a3ddcd033a5ab9e1552e4cf2f7859cec071e2584bc'
ENTRY='research_v2/goal_b/goal_b_coercivity_cert.json'
URL='https://raw.githubusercontent.com/rathmango/project-kelvin/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/'+ENTRY
def src(path=None):
    file=Path(path) if path else BASE/'references'/Path(ENTRY).name
    blob=file.read_bytes()
    if hashlib.sha256(blob).hexdigest()!=PIN:raise ValueError('unexpected version of input data')
    return json.loads(blob)
# Names as seen in the Coons-square coordinate frames.
SEAM=[['','a','12','-b'],['','8','24','-2'],['','','flat24','flat12']]
def outer(tag):
    (x,y),(u,v)=tag
    if x==u and x in (0,20):return (1 if x==0 else 2,y)
    if y==v and y in (0,20):return (0 if y==0 else 3,x)
def reconstruct(D,verbose=True,improve=False,reserve=Q(0)):
    if improve:
        from tip import universal,revised
        universal()
        assert max(Q(x[0]) for g in D["caps"] for x in g)<Q(651,100000)
    for (f,i,j),(_,lo,hi,metrics) in D['cells']:
        ids={(0,0),(0,19),(19,19)} if f==0 else ({(19,0),(0,19),(19,19)} if f==1 else {(19,0),(19,19)})
        low=list(map(Q,lo))
        assert all(d>=0 for d in low) and (min(low)==0)==((i,j) in ids)
        assert sum(d<=Q(85,1000) for d in low)<=1
        if min(low)==0:
            k=low.index(0)
            assert Q(hi[k])<Q(D['caps'][f][k][0])
    knots=list(map(Q,D['knots']))
    assert len(knots)==21 and all(x<y for x,y in zip(knots,knots[1:]))
    assert all(x+y==1 for x,y in zip(knots,knots[::-1]))
    coeff={tuple(k):tuple(map(Q,u)) for k,u in D['robin']}
    def charges(f,tag):
        t=outer(tag)
        if t is None:return (0,0)
        l,k=t;a=SEAM[f][l]
        if a in ('','8'):return (0,0)
        if a[0]=='-':a=a[1:];k=19-k
        if k==19 or (not k and a not in ('12','flat12')):return (0,0)
        low,hi,slow,fast=coeff[a,k]
        assert slow>0 and slow<=fast and low<=hi
        bound=low*(knots[k+1]-knots[k])*(slow if low>=0 else fast)
        return max(-bound,0),max(bound,0)
    rows=[[],[],[]]; rec=[];test=iter(D['local_bounds'])
    vols=[[],[],[]];cr=Q(1893,10000)
    assert [tuple(k) for k,_ in D['cells']]==list(product(range(3),range(20),range(20)))
    for (f,i,j),(_,lo,hi,metrics) in D['cells']:
        # The diagonal at the two off-axis corners is reversed.
        z=(i,j) in [(19,0),(0,19)]
        l,r=j+z,j+1-z
        bl,br,tr,tl=(i,l),(i+1,l),(i+1,r),(i,r)
        for T,metric in zip(((bl,br,tr),(bl,tr,tl)),metrics,strict=True):
            (a,b,c),ell,J0,J1=metric
            a,b,c,ell,J0,J1=map(Q,(a,b,c,ell,J0,J1))
            assert a>0 and c>0 and ell>0 and 0<J0<=J1
            w,V,ak,ratio,diam2,ev,er=map(Q,next(test))
            assert 0<w<=1 and V>=0
            # Crouzeix-Raviart DOF j is the integral mean on the opposite side.
            xy=[(knots[x],knots[y]) for x,y in T]
            tags=[tuple(sorted(set(T)-{q})) for q in T]
            (x,y),(s,t),(u,v)=xy
            jac=(s-x)*(v-y)-(u-x)*(t-y);A=abs(jac)/2
            def grad(j):
                x0,y0=xy[(j+1)%3];x1,y1=xy[(j+2)%3]
                gx=2*(y1-y0)/jac;gy=2*(x0-x1)/jac
                return (a*gx+b*gy,c*gy)
            def dist(t):
                (x,y),(u,v)=[(knots[r],knots[s]) for r,s in t]
                return ((u-x)/a)**2+((v-y-b*(u-x)/a)/c)**2
            assert max(map(dist,tags))==diam2
            costs=[charges(f,t) for t in tags]
            pt=J1*cr**2*diam2/ell;edge=cr*(1+cr)*diam2/A/ell*sum(r for r,_ in costs)
            assert ev==max(Q(1,50),5*V*pt/w)
            assert er==max(Q(2,25),Q(20,7)*edge/w)
            assert ak==w-(1+1/ev)*V*pt-(1+1/er)*edge and ak>0
            assert ratio==pt/ak
            prices=[0,0,0]
            if improve:
                w,V,ev,er,ak,prices,costs=revised(f,lo,J0,J1,A,cr,pt,T,tags,outer,SEAM,dist,costs,(a*c*ell)**2,diam2,ell,knots,reserve)
                ratio=pt/ak
            rec.append((ak,ratio))
            vec=list(map(grad,range(3)));M=A*J1/3;I=A*(J0+J1)/6
            H=[[A*w*ell*(x*s+y*t) for s,t in vec] for x,y in vec]
            for k,(neg,pos) in enumerate(costs):
                H[k][k]+=pos-(1+er)*neg-(1+ev)*V*M
                H[k][k]-=(1+er)*prices[k]*Q(25,16)*Q(11,10)
                v=[0,0,0];v[k-1]=1;v[k-2]=-1
                for l,m in product(range(3),repeat=2):
                    H[l][m]-=(1+er)*(Q(neg,3)+Q(25,16)*Q(9,10)*prices[k])*v[l]*v[m]
            assert all(isinstance(b,Q) for row in H for b in row)
            rows[f].append((tags,H,M,I))
            vols[f].append((A*J0,A*((J1+J0)/2)**2/J0,A*((J1-J0)/2)**2/J0))
    assert next(test,None) is None and len(rec)==2400
    if improve:
        if verbose:print('minimum budget',float(min(x[0] for x in rec)),'maximum ratio',float(max(x[1] for x in rec)))
        if reserve==0:
            assert min(x[0] for x in rec)>Q(1,4) and max(x[1] for x in rec)<Q(3,10000)
        elif reserve==Q(3,25):
            assert min(x[0] for x in rec)>Q(1,4) and max(x[1] for x in rec)<Q(4,10000)
        else:
            assert min(x[0] for x in rec)>Q(1,10) and max(x[1] for x in rec)<Q(1,1000)
    else:assert Q(D['a_min'])==min(a for a,b in rec)>Q(1,3)
    if not improve:assert max(b for a,b in rec)<=Q(D['k'])<Q(256,10**6)
    raw=(json.dumps(rows,separators=(',',':'),default=str)+'\n').encode()
    digest=hashlib.sha256(raw).hexdigest()
    if verbose:print('triangle matrices',len(rec),'digest',digest,flush=True)
    if not improve:assert digest==D['local_matrices_sha256']
    stats=[[sum(u) for u in zip(*g)] for g in vols]
    if verbose:
        for j,s in enumerate(stats):print('chart',j,'volume sums',*[round(float(v),9) for v in s])
    return rows,stats
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    D=src(*sys.argv[1:]);reconstruct(D)

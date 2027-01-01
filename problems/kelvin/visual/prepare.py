"""Create compact scene geometry directly from corrected patches and Bloch displacements."""
from pathlib import Path
import json,sys,base64
import numpy as np
sys.path.insert(0,str(Path('proofs').resolve()))
from curved import build,fix,split,move,ortho,sign,reverse,exps,idx,multi,GROUP,glue
from geometry import S
from film import triples,bern,shape
from spectrum import assemble
from waves import load
from emit import tag as macro_label
from stacks import init,Chart
def binary(X):
    a=np.asarray(X,dtype='<f4')
    assert np.isfinite(a).all()
    return base64.b64encode(a.tobytes()).decode('ascii')
def r(x):
    return np.round(x,9).tolist()
def tag(label):
    x,N,A,B=label
    return tuple(x),tuple(N),tuple(map(tuple,A)),tuple(map(tuple,B))
def witness(f,state,N=8):
    # The graded parameter mesh concentrates triangles near both endpoints.
    # Sample the corrected polynomials on nearly uniform physical triangles.
    sys.path.insert(0,str(Path('investigations/refinement').resolve()))
    from propose import grade,ber
    p,n,q,e=build('investigations/refinement/graded66.json')
    assert (p,n)==(6,6) and glue(p,n,q,e)==177200
    T,_=fix(p,n,q,e)
    out={}
    targets=np.asarray(triples(N),dtype=float)/N
    assert len(targets)==45
    regions=[]
    for part in split(p,n):
        verts=np.array(part)[[0,-1,p]]/p
        corners=np.array([grade(x,n,2.7) for x in verts])
        coords=np.linalg.solve(corners.T,targets.T).T
        inside=np.min(coords,axis=1)>-1e-10
        if np.any(inside):regions.append((part,inside,ber(p,coords[inside])))
    def put(t,X):
        if t in out:assert np.max(abs(out[t]-X))<1e-10
        out[t]=X
    swap=[triples(N).index((a,c,b)) for a,b,c in triples(N)]
    for z,m,B,Q in T:
        X=np.full((len(targets),3),np.nan)
        for part,inside,U in regions:
            pts=U@np.array([[v/Q for v in B[h]] for h in part])
            shared=np.isfinite(X[inside,0])
            assert not np.any(shared) or np.max(abs(pts[shared]-X[inside][shared]))<1e-10
            X[inside]=pts
        assert np.isfinite(X).all()
        for g in GROUP:
            t=move(g,z);R=np.eye(3)[list(g[0])]*np.array(g[1])[:,None]
            Y=X@R.T
            if sign(*g[:2])<0:Y=Y[swap]
            put(t,Y);put(reverse(t),Y[swap]-np.array(t[1])/2)
    assert len(out)==552
    Y=[]
    for k in range(len(f.macros)):
        t=tag(macro_label(f,k))
        Y.append(out[t]+np.array(t[0])/2)
    Y=np.array(Y)
    assert np.max(abs(Y-shape(2,np.array(triples(N))/N)[0]@f.lifted(state)))<.005
    return Y
def labels(F):return [[int(i),int(j),list(map(int,t)),len(vs)] for i,j,t,vs in F]
def extras(name):
    X,L,V,F,d=init(name)
    c=Chart(X,L,V,F,2)
    record,(z,A),p=c.solve()
    Q=(c.Q+(c.E@z).reshape(c.Q.shape))@A
    print('stack',name,'area',record['cost'],flush=True)
    return dict(sites=r(X@A),L=r(L@A),faces=labels(F),mesh=binary(Q),S=record['cost'])
def waves(f,H,periods=(2,3,4,6,8,12)):
    out=[]
    for m in periods:
        q=np.array([2/m,0.,0.])
        a,V=H.modes(q,7,full=True)
        # Choose the lowest polarization with greatest overlap with a z-directed wave.
        deg=np.sum(abs(a-a[0])<1e-6)
        W=V[:138,:deg]
        target=np.exp(1j*np.pi*f.V[:,0]/m)[:,None]*np.array([.0,.0,1.])
        u=np.linalg.lstsq(W,target.ravel(),rcond=None)[0]
        if np.linalg.norm(u)<1e-5:u[0]=1
        v=V[:,:deg]@u
        v=v/np.max(np.linalg.norm(v[:138].reshape(-1,3),axis=1))
        disp=(f.moving(np.pi*q)@v).reshape(-1,3)[f.tri]*np.exp(1j*np.pi*(f.shift@q))[:,:,None]
        A,M,B=H.on(q)
        assert max(abs(B@v))<1e-6
        # Full quasiperiodic seams, including periodic crossings, are checked in JS data order.
        seen={};err=0
        for y,d in zip(f.X0.reshape(-1,3),disp.reshape(-1,3)):
            o=np.floor((y+1e-7)/2)
            k=tuple(np.round(y-2*o,6));w=d*np.exp(-1j*np.pi*(o@q))
            if k in seen:err=max(err,max(abs(w-seen[k])))
            seen[k]=w
        assert err<1e-8
        out.append(dict(period=m,value=float(a[0]),re=binary(disp.real),im=binary(disp.imag)))
        print('wave',m,a[0],err,flush=True)
    return out
if __name__=='__main__':
    f,state,pres=load(2,1)
    Y=witness(f,state)
    chart=dict(sites=r(S),L=r(2*np.eye(3)),faces=labels(f.faces),mesh=binary(f.lifted(state)),patch=binary(Y),flat=binary(f.X0[:,[0,5,2],:]))
    if sys.argv[1:]==['--geometry']:
        target=Path('visual/models.json')
        data=json.loads(target.read_text())
        assert all(chart[key]==data['S'][key] for key in ('sites','L','faces','flat'))
        previous=np.frombuffer(base64.b64decode(data['S']['patch']),dtype='<f4').reshape(Y.shape)
        print('sample shape',Y.shape,'maximum coordinate change from saved model',np.max(abs(Y-previous)))
        data['S']['patch']=chart['patch']
        target.write_text(json.dumps(data,separators=(',',':')))
        raise SystemExit
    H=assemble(f,state,pres)
    chart['waves']=waves(f,H)
    payload=dict(S=chart)
    for name in ['bcc','ST','T','Tt']:payload[name]=extras(name)
    Path('visual/models.json').write_text(json.dumps(payload,separators=(',',':')))

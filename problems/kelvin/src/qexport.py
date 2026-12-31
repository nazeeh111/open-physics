"""Transfer the symmetric quadratic equilibrium and canceling quadratic forms to a rational basis."""
import sys,json
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'proofs'))
from model import Model,O
import numpy as np
from waves import load
from scipy.spatial import cKDTree
def export(tpath):
    model=Model()
    f,x,pr=load(2,1)
    P=np.load(tpath)
    assert P['worst']>0 and P['base']==1.52 and P['penalty']==1
    keys=sorted(model.nodes)
    ref=np.array(keys)/model.M
    y=f.raw%2
    d,idx=cKDTree(y,boxsize=2).query(ref)
    assert d.max()<.001 and len(np.unique(idx))==468
    index=dict(zip(keys,idx))
    r=f.raw[idx]-ref;r-=2*np.rint(r/2)
    r+=(f.transform@x).reshape(-1,3)[idx]
    L=[];k=0
    for name in keys:
        H=model.nodes[name][1]
        for i in range(3):
            a=np.array([float(v.get(name,(0,0,0))[i]) for v in model.invariants])
            for n,w in H.items():
                a+=float(w)*np.array([float(v.get(n,(0,0,0))[i]) for v in model.invariants])
            L.append(a)
    seed=np.linalg.lstsq(np.array(L),r.ravel(),rcond=None)[0]
    print('invariant residual',abs(np.array(L)@seed-r.ravel()).max(),flush=True)
    assert abs(L@seed-r.ravel()).max()<1e-12
    Path('.scratch/qstart.json').write_text(json.dumps([*(float(v) for v in seed),pr]))
    data=[]
    for tag in sorted(model.faces):
        ids=model.byface[tag]
        k=next(j for j,t in enumerate(f.facesets) if t=={index[n] for n in model.faces[tag]})
        a,b,t,_=f.faces[k]
        assert tag[0] in (O[a],O[b])
        sign=1 if O[a]==tag[0] else -1
        dofs=np.concatenate([np.arange(f.offset[v],f.offset[v+1]) for v in sorted(f.facesets[k])])
        T=np.zeros((len(dofs),len(ids)))
        for j,i in enumerate(ids):
            n,l=model.labels[i];w=index[n]
            B=f.frame[w]
            t=np.array(model.nodes[n][0][l],dtype=float)
            T[(dofs>=f.offset[w])&(dofs<f.offset[w+1]),j]=B.T@t
            assert abs(B@B.T@t-t).max()<1e-9
        R=sign*T.T@P['arr_'+str(k)]@T
        # Drop one vertex from every trace. Only differences from this anchor are used.
        verts=[i for i,key in enumerate(ids) if len(model.nodes[model.labels[key][0]][0])==3]
        keep=[i for i in range(len(ids)) if i not in verts[:3]]
        Y=R[np.ix_(keep,keep)]
        data.append([int(round(z*10**11)) for z in Y[np.triu_indices(len(keep))]])
    Path('proofs/transfer.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
    print('trace matrices',len(data),sum(map(len,data)))
if __name__=='__main__':export(sys.argv[1])

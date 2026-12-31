"""Round each shared geometric degree of freedom once. Only for witness creation."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'proofs'))
from curved import *
def weld(inputpath,outputpath):
    p,n,q,entries=build(inputpath)
    sk=skeleton()
    m=lcm(*(v.denominator for V in sk.values() for r in V for v in r),2)
    r=m*p*n
    def incidences():
        for h,(tag,mult,P) in enumerate(entries):
            for g in GROUP:
                target=move(g,tag)
                x=target[0]
                C,A,B=[tuple(int(v*m) for v in u) for u in sk[target]]
                if sign(*g[:2])<0:A,B=B,A
                for (c,a,b),V in P.items():
                    Y=ortho(g,V)
                    ref=tuple(c*w+a*t+b*u+v*(r//2) for w,t,u,v in zip(C,A,B,x))
                    key=tuple(v%(2*r) for v in ref)
                    t=tuple(v*(q//2)-2*q*(l//(2*r)) for v,l in zip(x,ref))
                    yield h,(c,a,b),key,g,Y,t
    vals=defaultdict(list)
    for h,k,key,g,Y,t in incidences():
        vals[key].append(tuple(x+y for x,y in zip(Y,t)))
    means={key:tuple(round(F(sum(v),len(v))) for v in zip(*L)) for key,L in vals.items()}
    data=json.loads(Path(inputpath).read_text())
    idxs={k:i for i,k in enumerate(exps(p*n))}; largest=0
    for h,k,key,g,Y,t in incidences():
        if g[0]!=(0,1,2) or g[1]!=(1,1,1):continue
        y=sub(means[key],t)
        largest=max(largest,max(map(abs,sub(y,Y))))
        data['fans'][h][1][idxs[k]]=y
    assert largest<50,largest
    print('max adjustment in integer units',largest,flush=True)
    Path(outputpath).write_text(json.dumps(data,separators=(',',':'))+'\n')
if __name__=='__main__':weld(sys.argv[1],sys.argv[2])

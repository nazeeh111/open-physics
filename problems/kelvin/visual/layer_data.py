"""Export checked face fans from all seven- and eight-bit contexts for the interactive atlas."""
import sys,json
from pathlib import Path
sys.path.insert(0,str(Path('proofs').resolve()))
from laminate import *
def swap(x):return x[2],x[1],x[0]
def center(P):return mul(F(1,len(P)),tuple(map(sum,zip(*P))))
def grid():
    data=library();L=transfer(data)
    models=[];index={}
    moves={}
    def record(PP):
        key=tuple(PP)
        v=sum(dot(c,cross(p,q)) for c,P in PP for p,q in zip(P,P[1:]+P[:1]))/6
        assert v==4096 and len(PP) in (12,14,15,16)
        if key not in index:
            def pack(x):return [round(float(t)/16,9) for t in x]
            index[key]=len(models)
            models.append([[pack(c),*[pack(x) for x in P]] for c,P in PP])
        return index[key]
    plane=[];gaps=[];areas=[]
    for bits,q in data.items():
        out={};moves[bits]=out
        for t in q:
            if t=='i':continue
            out[t]={}
            A=q[t][1]
            cnt=extended(q)
            for r,((layer,k),P,V,_) in A.items():
                c=center(P)
                if layer in (-1,0) and k=='i':
                    h=(q[t][0]/2+(L[bits[:-1]]-cnt/2)*(1 if layer==-1 else -1)/(3-bits[3]))/2
                    o=(0,0,0) if h>=0 else r
                    c=add(c,mul(3*h/dot(V,sub(c,o)),sub(o,c)))
                out[t][r]=(c,P)
        plane.append([record(out[t].values()) for t in ('ab' if bits[3] else 'abz')])
        areas.append(cost(data,L,bits)[1])
    for seq in product(range(2),repeat=8):
        fans=[]
        for r,((layer,t),P,V,_) in data[seq[:7]]['i'][1].items():
            c=center(P)
            if t!='i' and layer in (0,1):
                perm=swap if layer==1 else lambda x:x
                y,R=moves[seq[layer:layer+7]][t][mul(-1,perm(r))]
                assert set(P)=={add(r,perm(x)) for x in R}
                c=add(r,perm(y))
            fans.append((c,P))
        gaps.append(record(fans))
    print('exported',len(models),'templates for',len(plane),'planes and',len(gaps),'gap contexts')
    Path('visual/layers.json').write_text(json.dumps(dict(models=models,plane=plane,gaps=gaps,areas=areas),separators=(',',':')))
if __name__=='__main__':grid()

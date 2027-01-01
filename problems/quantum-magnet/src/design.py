"""Small exact design search over cube footprints and CSS spectator choices."""
from itertools import combinations, combinations_with_replacement, permutations
from functools import lru_cache
import json, math
import numpy as np
from scipy.sparse import csr_matrix
from scipy.stats import poisson
from thermal import ROOT, basis, kernel, code, reduce_word

def translate(f,a):
    return sum(1<<(i^a) for i in range(8) if f>>i&1)

def norm(f):
    return min(translate(f,i) for i in range(8))

def action(f,a,b,c):
    return norm(sum(1<<((a*(i&1))^(b*((i>>1)&1))^(c*(i>>2)))
                    for i in range(8) if f>>i&1))

def orbits():
    words=sorted(set(norm(x) for x in range(1,256) if x.bit_count() in (2,4,6)))
    actions=[{i:action(i,a,b,c) for i in words}
             for a,b,c in permutations(range(1,8),3) if a^b^c]
    assert len(actions)==168
    sizes={x:len(set(translate(x,i) for i in range(8))) for x in words}
    counts={}
    for f,g in combinations_with_replacement(words,2):
        if f.bit_count()+g.bit_count()>8: continue
        fg=min(tuple(sorted((s[f],s[g]))) for s in actions)
        counts[fg]=counts.get(fg,0)+sizes[f]*sizes[g]*(1+(f!=g))
    assert sum(counts.values())==sum(math.comb(8,i)*math.comb(8,j)
        for i in [2,4,6] for j in [2,4,6] if i+j<=8)
    return counts

def cube(f,g):
    X=[translate(f,i)|(translate(g,i)<<8) for i in range(8)]
    Z=[translate(g,i)|(translate(f,i)<<8) for i in range(8)]
    assert all((x&z).bit_count()%2==0 for x in X for z in Z)
    return dict(n=16,k=16-len(basis(X))-len(basis(Z)),X=X,Z=Z)

def min_distance(c):
    n=c['n']; v=basis(c['Z'])
    for j in range(1,n+1):
        for inds in combinations(range(n),j):
            x=sum(1<<i for i in inds)
            if not any((x&s).bit_count()%2 for s in c['X']) and reduce_word(x,v):
                return j
    raise ValueError('trivial code')

def logical_bases(c):
    def get(A,B):
        d=basis(B)
        res=[]
        for a in kernel(A,c['n']):
            u=reduce_word(a,d)
            if u: d[u.bit_length()-1]=u; res.append(a)
        return res
    X=get(c['Z'],c['X']); Z=get(c['X'],c['Z'])
    assert len(X)==len(Z)==c['k']
    for i,x in enumerate(X):
        j=next(j for j in range(i,len(Z)) if (Z[j]&x).bit_count()%2)
        Z[i],Z[j]=Z[j],Z[i]
        for j,z in enumerate(Z):
            if j!=i and (x&z).bit_count()%2: Z[j]^=Z[i]
    assert all((x&z).bit_count()%2==(i==j) for i,x in enumerate(X) for j,z in enumerate(Z))
    return X,Z

def distribution(checks,measure,n,beta,times,mod=0.,tail=2e-14):
    """Full joint syndrome/logical label law. First k bits are logical."""
    k=len(measure); detectors=measure+list(basis(checks).values())
    assert len(basis(detectors))==len(detectors)<=18
    shifts=[sum(((d>>i)&1)<<j for j,d in enumerate(detectors)) for i in range(n)]
    labels=np.arange(1<<len(detectors),dtype=np.int32)
    # Solve for actual energy on the syndrome coordinates independently of logicals.
    rows=detectors[k:]
    det={row.bit_length()-1:(row,1<<j) for j,row in enumerate(rows)}
    rank=len(det)
    energy=np.zeros(1<<rank)
    for i,r in enumerate(checks):
        u=r; mask=0
        while u:
            a,b=det[u.bit_length()-1]; u^=a; mask^=b
        energy += (1+mod*math.cos((i+1)*math.sqrt(2)))*np.array([(j&mask).bit_count()%2 for j in range(1<<rank)])
    E=np.repeat(energy,1<<k)
    P=[]; dest=[]; stay=np.ones(len(E))
    for h in sorted(set(shifts)):
        tgt=labels^h
        rate=shifts.count(h)/n/(1+np.exp(beta*(E[tgt]-E)))
        P.append(rate); dest.append(tgt); stay-=rate
    P.append(stay); dest.append(labels)
    M=csr_matrix((np.concatenate(P),(np.concatenate(dest),np.tile(labels,len(P)))),shape=(len(E),)*2)
    pi=np.exp(-beta*E)
    assert min(stay)>=-1e-13 and np.max(abs(M@pi-pi))<2e-12
    K=int(poisson.isf(tail,n*max(times)))
    while poisson.sf(K,n*max(times))>tail: K+=1
    weights=poisson.pmf(np.arange(K+1)[:,None],n*np.array(times)[None,:])
    out=np.zeros((len(times),len(E)))
    p=np.zeros(len(E)); p[0]=1
    for step in range(K+1):
        for i in np.flatnonzero(weights[step]): out[i]+=weights[step,i]*p
        if step!=K: p=M@p
    assert abs(out.sum(axis=1)-1).max()<5e-11
    out/=out.sum(axis=1,keepdims=True)
    return out.reshape(len(times),-1,1<<k)

@lru_cache(None)
def subspaces(k):
    """Sorted sets of vectors by dimension, including 0."""
    levels=[[(0,)]]
    for i in range(k):
        nxt=set()
        for b in levels[-1]:
            for x in range(1,1<<k):
                if all((x^a)>=x for a in b):
                    nxt.add(tuple(sorted(b+tuple(x^a for a in b))))
        levels.append(sorted(nxt))
    return levels

def perp(k,B):
    return tuple(x for x in range(1<<k) if all((x&b).bit_count()%2==0 for b in B))

@lru_cache(None)
def flags(k):
    # Each small subspace plus one generated coset gives the next larger space.
    pairs=[]
    for level in subspaces(k)[:-1]:
        for b in level:
            for v in range(1,1<<k):
                if all((v^a)>=v for a in b):
                    pairs.append((b,tuple(sorted(b+tuple(v^a for a in b)))))
    index={pair:i for i,pair in enumerate(pairs)}
    dual=np.array([index[(perp(k,c),perp(k,b))] for b,c in pairs])
    assert (dual[dual]==np.arange(len(dual))).all()
    return pairs,dual

@lru_cache(None)
def tables(k):
    # group all flags of a dimension; for each, order labels by C coset then B coset.
    pairs,_=flags(k)
    answer=[]
    for i in range(k):
        ids=[]; order=[]
        for j,(b,c) in enumerate(pairs):
            if len(b)!=1<<i: continue
            ell=next(x for x in c if x not in b)
            block=[]
            for v in range(1<<k):
                if all((v^a)>=v for a in c):
                    for a in (v,v^ell): block += [a^u for u in b]
            assert sorted(block)==list(range(1<<k))
            ids.append(j); order.append(block)
        answer.append((np.array(ids),np.array(order,dtype=np.int16)))
    return answer

def score(p):
    k=p.shape[1].bit_length()-1
    scores=np.zeros(len(flags(k)[0]))
    for i,(ids,order) in enumerate(tables(k)):
        for a in range(0,len(ids),128):
            idx=ids[a:a+128]; sel=order[a:a+128]
            probs=np.take(p,sel,axis=1)
            probs=probs.reshape(len(p),len(idx),-1,2,1<<i)
            scores[idx]=probs.sum(axis=4).max(axis=3).sum(axis=(0,2))
    return scores

def one(p,B,C):
    """Independent grouping for one flag by binary canonical coset labels."""
    db=basis(B); dc=basis(C)
    block={}
    for j in range(p.shape[1]):
        key=reduce_word(j,dc)
        sub=reduce_word(j,db)
        t=block.setdefault(key,{})
        t[sub]=t.get(sub,0)+p[:,j]
    assert all(len(t)==2 for t in block.values())
    return sum(np.maximum(*t.values()).sum() for t in block.values())

def words(vectors,b):
    return [hex(x) for x in vectors], [hex(combine(vectors,x)) for x in basis(b).values()]

def combine(vectors,x):
    y=0
    for i,u in enumerate(vectors):
        if x>>i&1: y^=u
    return y

def optimize(c,beta,time=40):
    xb,zb=logical_bases(c)
    k=c['k']
    p=distribution(c['Z'],zb,c['n'],beta,[time])[0]
    q=distribution(c['X'],xb,c['n'],beta,[time])[0]
    pairs,dual=flags(k)
    a=score(p); b=score(q)[dual]; scoreAB=a*b
    win=int(np.flatnonzero(scoreAB>=scoreAB.max()-1e-11)[0])
    B,C=pairs[win]; Bz,Cz=pairs[dual[win]]
    assert abs(one(p,B,C)-a[win])<1e-12 and abs(one(q,Bz,Cz)-b[win])<1e-12
    lx=combine(xb,next(u for u in C if u not in B))
    lz=combine(zb,next(u for u in Cz if u not in Bz))
    assert (lx&lz).bit_count()%2==1
    return dict(Fe=float(scoreAB[win]),P_X=float(a[win]),P_Z=float(b[win]),beta=beta,flag=win,
                flags=len(pairs),ties=int(np.count_nonzero(scoreAB>=scoreAB.max()-1e-11)),
                B=B,C=C,xb=words(xb,B)[0],zb=words(zb,Bz)[0],extra_X=words(xb,B)[1],
                extra_Z=words(zb,Bz)[1],lx=hex(lx),lz=hex(lz))

def fixed(c,sel,beta,times,mod=0.):
    k=c['k']; B=tuple(sel['B']); C=tuple(sel['C'])
    xb,zb=logical_bases(c)
    p=distribution(c['Z'],zb,c['n'],beta,times,mod)
    q=distribution(c['X'],xb,c['n'],beta,times,mod)
    px=[float(one(row,B,C)) for row in p]
    pz=[float(one(row,perp(k,C),perp(k,B))) for row in q]
    fe=[a*b for a,b in zip(px,pz)]
    assert np.max(np.diff(fe))<1e-10
    return dict(beta=beta,mod=mod,times=times,P_X=px,P_Z=pz,Fe=fe)

def main():
    rows=[]
    for (f,g),multiplicity in sorted(orbits().items()):
        c=cube(f,g); w=f.bit_count()+g.bit_count()
        r=dict(f=f,g=g,k=c['k'],w=w,d=min_distance(c),pairs=multiplicity)
        rows.append(r)
        if r['k']>6: continue
        r['unit']=optimize(c,2.)
        r['incident']=r['unit'] if w==8 else optimize(c,16./w)
        print(f,g,r['k'],r['d'],*(round(r[x]['Fe'],9) for x in ['unit','incident']),flush=True)
    winner=max((d for d in rows if 'unit' in d),key=lambda d:d['unit']['Fe'])
    haah=code('haah',2)
    # The concrete masks and ordering differ from the representative.
    h=optimize(haah,2.)
    print('actual Haah coordinates',h,flush=True)
    answer={'rows':rows,'winner':[winner['f'],winner['g']],'haah':h}
    times=[0,.02,.05,.1,.2,.5,1,2,5,10,20,40,80,160]
    for name,c,sel in [('best',cube(winner['f'],winner['g']),winner['unit']),('haah',haah,h)]:
        answer[name+'_test']=[fixed(c,sel,beta,times,mod) for beta,mod in [(0,0),(1,0),(1.5,0),(2,0),(2,.05),(2.5,0),(3,0)]]
    (ROOT/'runs'/'design.json').write_text(json.dumps(answer,indent=2)+'\n')
if __name__=='__main__': main()

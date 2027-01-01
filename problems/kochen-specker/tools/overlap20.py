"""An exact search over partial isometries of the unique twenty-ray set."""
from collections import Counter
from itertools import combinations,permutations
from never import parse,dot,plus,multiply
from example20 import example
if not __debug__:raise SystemExit("Enable assertions")
zero=((0,0),(0,0))
def neg(x):return tuple(tuple(-v for v in a) for a in x)
def cross(u,v):
    return [plus(multiply(u[i-2],v[i-1]),neg(multiply(v[i-2],u[i-1]))) for i in range(3)]
def same(u,v):return all(a==zero for a in cross(u,v))
V=[[parse(u) for u in v] for v in example()['rays']]
assert len(V)==20
K=range(20)
A=[dot(u,u) for u in V]
assert zero not in A and not any(same(V[i],V[j]) for i,j in combinations(K,2))
D=[[dot(u,v) for v in V] for u in V]
def classes():
    forms=[]
    def label(i,j):
        x=multiply(D[i][j],D[i][j]);y=multiply(A[i],A[j])
        for q,(v,w) in enumerate(forms):
            if multiply(x,w)==multiply(y,v):return q
        forms.append((x,y))
        return len(forms)-1
    m=[[label(i,j) for j in K] for i in K]
    print(len(forms),'squared cosines, including the diagonal')
    assert len(forms)==80
    return m
def exact(M,d=9):
    # List all nonidentity partial maps of size >= d. One recursive
    # include-or-skip choice for each *source* index. Every partial map
    # extends to a maximal one, by finiteness.
    mask=[[sum(1<<j for j in K if M[i][j]==k) for k in range(1+max(max(v) for v in M))] for i in K]
    found=set();calls=0
    def step(taken,options,moved):
        nonlocal calls
        calls+=1
        if len(taken)+len(options)<d:return
        if not moved and not any(v&~(1<<i) for i,v in options):return
        if not options:
            found.add(taken);return
        k=min(range(len(options)),key=lambda k:(options[k][1].bit_count(),options[k][0]))
        i,bits=options[k];others=options[:k]+options[k+1:]
        while bits:
            q=bits&-bits;bits-=q;j=q.bit_length()-1
            rest=[(u,w) for u,b in others if (w:=b&~q&mask[j][M[i][u]])]
            step(taken|frozenset([(i,j)]),rest,moved or i!=j)
        if len(others)+len(taken)>=d:step(taken,others,moved)
    step(frozenset(),[(i,(1<<20)-1) for i in K],False)
    print('Decision nodes',calls,'nonidentity matches of size at least',d,dict(Counter(map(len,found))))
    return sorted(sorted(m) for m in found)
def assignment(w,verbose=True):
    n=len(w)
    adj=[{j for j in range(n) if dot(v,w[j])==zero} for v in w]
    bases=[set(t) for t in combinations(range(n),3) if all(j in adj[i] for i,j in combinations(t,2))]
    def visit(on):
        miss=next((B for B in bases if B.isdisjoint(on)),None)
        if miss is None:yield on
        else:
            for i in sorted(miss):
                if adj[i].isdisjoint(on):yield from visit(on|{i})
    choices=list(visit(set()))
    assert len({tuple(sorted(c)) for c in choices})==len(choices)
    if verbose:
        assert n==30 and len(bases)==17 and sum(map(len,adj))==126 and len(choices)==43
    if verbose:print('Union',n,'rays',len(bases),'bases',sum(map(len,adj))//2,'edges',len(choices),'markings on basis rays')
    if choices:
        s=choices[0];assert all(len(s&B)==1 for B in bases) and all(s.isdisjoint(adj[i]) for i in s)
        if verbose:print('One colouring',sorted(s))
    return len(choices)
def scale(k,v):return [multiply(k,x) for x in v]
def actual(f):
    # Map a source triple u,v,w to target lines x,y,z. Fix the global
    # scalar using the u -> x pair, then eliminate all denominators.
    for (u,x),(v,y),(w,z) in permutations(f,3):
        if D[u][v]==zero or D[u][w]==zero or dot(V[u],cross(V[v],V[w]))==zero:continue
        assert D[x][y]!=zero and D[x][z]!=zero
        bv=multiply(A[u],D[x][y]);bw=multiply(A[u],D[x][z])
        U=scale(multiply(bv,bw),V[x])
        B=scale(multiply(multiply(A[x],D[u][v]),bw),V[y])
        C=scale(multiply(multiply(A[x],D[u][w]),bv),V[z])
        src=[V[u],V[v],V[w]]
        image=[U,B,C]
        for i,j in combinations([0,1,2],2):
            if multiply(dot(image[i],image[j]),A[u])!=multiply(dot(src[i],src[j]),dot(U,U)):return
        assert all(multiply(dot(r,r),A[u])==multiply(dot(s,s),dot(U,U)) for r,s in zip(image,src))
        def apply(ray):
            terms=[scale(dot(ray,cross(src[k-2],src[k-1])),image[k]) for k in range(3)]
            return [plus(plus(t[0],t[1]),t[2]) for t in zip(*terms)]
        W=[apply(v) for v in V]
        assert all(dot(a,a)!=zero for a in W)
        hits=[(i,j) for i in K for j in K if same(W[i],V[j])]
        if hits==f:return W
        return
    raise AssertionError('No central triple found')
def extra(L):
    tested=[]
    for i,j in combinations(range(len(L)),2):
        if dot(L[i],L[j])!=zero:continue
        v=cross(L[i],L[j])
        if any(same(v,w) for w in L+tested):continue
        assert assignment(L+[v],False)
        tested.append(v)
    print('All one-ray completions colourable',len(tested))
    return len(tested)
def run():
    m=classes()
    high=max(sum(dot(cross(V[i],V[j]),w)==zero for w in V) for i,j in combinations(K,2))
    print('Most in one plane',high)
    assert high==5 and high+1<9
    found=exact(m)
    assert Counter(map(len,found))=={9:25,10:2}
    good=Counter()
    for f in found:
        W=actual(f)
        if not W:continue
        print('Matched rays',len(f),f)
        U=V+[v for i,v in enumerate(W) if i not in dict(f)]
        assert 30<=len(U)<=31 and assignment(U)
        if len(U)==30:assert extra(U)==12
        good[len(U)]+=1
    print('Verified placements by union size',dict(good))
    assert good=={30:2}
    return good
if __name__=='__main__':run()

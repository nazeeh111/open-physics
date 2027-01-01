"""Exact threshold graphs for small Pauli penalty Hamiltonians.
The reachability and sign tests enumerate physical Pauli labels and do
not require approximating Boltzmann factors or resolving numerical gaps.
"""
import itertools as it
import json,random
from pathlib import Path
from collections import Counter
ROOT=Path(__file__).resolve().parents[1]
V=range(16)
P=range(256)
par=[i.bit_count()%2 for i in P]
# X sites are the low nibble, Z sites are the high nibble.
sites=[[x<<i for x in [1,16,17]] for i in range(4)]
one=sum(sites,[])
def sym(a,b):return par[(a>>4)&b]^par[a&(b>>4)]
def span(A):
    group=[0]
    for a in A:
        if a not in group:group+=[b^a for b in group]
    return group
axes=[span(choices) for choices in it.product(*sites)]
def graph_basis(mask):
    S=[1<<j for j in range(4)]
    for j,(a,b) in enumerate(it.combinations(range(4),2)):
        if mask>>j&1:
            S[a]|=16<<b;S[b]|=16<<a
    return S
def case(S,J,terms):
    stab=span(S)
    assert len(stab)==16 and all(not sym(s,t) for s in S for t in S)
    assert len(span([a for a,w in terms]))==16
    assert all(sum(abs(w) for a,w in terms if (stab[a]|(stab[a]>>4))>>i&1)<=J for i in range(4))
    change=[sum(sym(p,s)<<i for i,s in enumerate(S)) for p in P]
    assert set(change)==set(V)
    E=[sum(abs(w)*(par[a&v]^(w<0)) for a,w in terms) for v in V]
    shifts=[change[p] for p in one]
    moves={a:[p for p in one if change[p]==a] for a in shifts}
    groups={}
    counts=Counter()
    seen=set()
    for s in V:
        reach={0};todo=[0]
        while todo:
            u=todo.pop()
            for m in one:
                q=u^m
                if q not in reach and 3*(E[s^change[q]]-E[s])<=2*J:
                    reach.add(q);todo.append(q)
        C={s^change[p] for p in reach}
        K={i for i,g in enumerate(stab) if g in reach}
        assert len(C)*len(K)==len(reach)
        if len(C)<16:counts['proper_components']+=1
        W=[]
        for w in V:
            if any(par[k&w] for k in K):
                counts['loop_exclusions']+=1;continue
            # Test the block bound directly on all oriented moves, using
            # both source and translated transition weights.
            mismatch=False;reverse_only=False;forward_only=False
            for u in C:
                rhs=2*J+3*(E[s]-E[u])
                for p in moves:
                    a=3*(E[u^p]-E[u])
                    b=3*(E[u^w^p]-E[u^w])
                    if a!=b and min(a,b)<=rhs:
                        mismatch=True
                        reverse_only|=a<=rhs<b
                        forward_only|=b<=rhs<a
            invariant=all(u^w in C and E[u^w]==E[u] for u in C)
            if not invariant:
                assert mismatch,(s,w,C,K,E)
                counts['mismatch_exclusions']+=1
            else:W.append(w)
            if reverse_only:counts['reverse_witnesses']+=1
            if forward_only:counts['forward_witnesses']+=1
        assert len(span(W))==len(W)
        U=tuple(sorted(s^w for w in W))
        if U in groups:
            G=groups[U]
        else:
            assert not seen.intersection(U)
            seen.update(U)
            # Independent witness: explicitly find commuting representatives
            # in the actual physical sublevel graph, skipping symmetrization.
            G=None
            for ax in axes:
                candidate=[g for g in ax if change[g] in W]
                if {change[g] for g in candidate}==set(W) and set(candidate)<=reach:
                    G=candidate;break
            assert G is not None,(s,C,W,K,E)
            groups[U]=G
        assert set(G)<=reach
        assert {s^change[g] for g in G}==set(U)
        assert all(not sym(a,b) for a,b in it.product(G,repeat=2))
        counts['block_size_'+str(len(W))]+=1
    assert seen==set(V)
    assert sum(counts[k] for k in counts if k.startswith('block_'))==16
    return counts
def main():
    rng=random.Random(59302);stats=Counter();examples={}
    n=0
    for mask in range(64):
        S=graph_basis(mask)
        rows=[]
        # Independent generators with tied, polarized and split penalties.
        for weights in [(1,)*4,(1,1,1,3),(1,2,3,5),(1,1,5,5)]:
            rows.append(list(zip((1,2,4,8),weights)))
        for _ in range(36):
            keys=list(range(1,16));rng.shuffle(keys)
            basis=[]
            for key in keys:
                if key not in span(basis):basis.append(key)
                if len(basis)==4:break
            tail=[a for a in keys if a not in basis]
            choices=(1,1,-1) if _%2 else (1,2,3,-1,-2)
            rows.append([(a,rng.choice(choices)) for a in basis+tail[:rng.randrange(0,12)]])
        for terms in rows:
            stab=span(S)
            J=max(sum(abs(w) for a,w in terms if (stab[a]|(stab[a]>>4))>>i&1) for i in range(4))
            count=case(S,J,terms)
            stats.update(count)
            for k,v in count.items():
                if v and k not in examples:
                    examples[k]=dict(graph=mask,generators=S,terms=terms,J=J)
            n+=1
    # Controlled near-cat example. The last two terms cancel whenever the
    # chosen pair is satisfied, while their presence forces full check rank.
    S=[0x0f,0x30,0x60,0xc0]
    pair_labels=[2,4,8,6,12,14]
    for a,w,shift in it.product(pair_labels,[2,3,4,8],range(16)):
        terms=[(j,w) for j in pair_labels]+[(1,1),(1^a,-1)]
        terms=[(j,h*(-1)**par[j&shift]) for j,h in terms]
        J=3*w+2
        count=case(S,J,terms)
        stats.update(count)
        for k,v in count.items():
            if v and k not in examples:
                examples[k]=dict(graph='cat',generators=S,terms=terms,J=J)
        n+=1
    print(n,dict(stats),flush=True)
    assert stats['loop_exclusions'] and stats['mismatch_exclusions']
    assert stats['reverse_witnesses'] and stats['forward_witnesses']
    assert any(k.startswith('block_size_') and k!='block_size_1' for k in stats)
    out=dict(cases=n,labels=16*n,ordered_pairs=256*n,stats=dict(stats),first_examples=examples)
    (ROOT/'runs'/'four_signs.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()

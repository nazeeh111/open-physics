"""Enumerate cyclic well changes and distinct flux selections."""
from itertools import product
def checks():
    tests=double=hidden=sole=wrong=0
    for q in range(4,10):
        adjacent={1,q-1}
        for changes in product(range(q),repeat=4):
            k=sum(changes)%q
            if k in adjacent or k==0:
                continue
            for color in product((0,1),repeat=4):
                flux=[sum(a for a,c in zip(changes,color) if c==j)%q for j in (0,1)]
                nonzero=[j for j in range(2) if flux[j]]
                if len(nonzero)==2:
                    witness=[next(i for i in range(4) if color[i]==j and changes[i]) for j in nonzero]
                    assert len(set(witness))==2
                    double+=1
                else:
                    assert len(nonzero)==1
                    c=nonzero[0]
                    assert flux[c]==k
                    witness=[i for i in range(4) if color[i]==c and changes[i]]
                    assert len(witness)>=2 or changes[witness[0]]==k
                    sole+=1
                    hidden+=len(witness)>=2 and all(changes[i] in adjacent for i in witness)
                wrong += all(a in adjacent or a==0 for a in changes)
                tests+=1
    assert hidden and wrong
    return tests,double,sole,hidden,wrong
if __name__=="__main__":
    print("changes, double flux, sole flux, hidden sole changes, failed single-witness rules",*checks())

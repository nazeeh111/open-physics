"""Equality examples and the tiny cost check for a plane without an orthogonal pair."""
from itertools import combinations,combinations_with_replacement
from overlap20 import D,zero
if not __debug__:raise SystemExit('Enable assertions.')
def witness():
    V=range(19)
    N={i for i in V if D[i][19]==zero}
    E=[{i,j} for i,j in combinations(V,2) if D[i][j]==zero]
    B=[set(t) for t in combinations(V,3) if all(set(p) in E for p in combinations(t,2))]
    assert N=={8,10,15,18} and len(B)==11
    cases={8:{0,5,8,11,13,16},10:{0,6,7,10,12,14},
           15:{0,5,7,12,14,15},18:{0,5,7,12,13,18}}
    for i,c in cases.items():
        assert c&N=={i} and all(len(c&e)<=1 for e in E) and all(len(c&t)==1 for t in B)
    def search(m):
        u=next((t for t in B if not t&m),None)
        if u is None:
            yield m;return
        for i in u:
            if all(D[i][j]!=zero for j in m):yield from search(m|{i})
    good=list(search(set()))
    assert len(good)==21 and all(N&m for m in good)
    print("Number of allowed markings by prescribed omissions in the plane")
    for j in (2,3):
        for c in combinations(sorted(N),j):
            count=sum(not m.intersection(c) for m in good)
            assert count
            print(c,count)
def check_cost():
    sizes=[]
    for count in range(1,6):
        for p in combinations_with_replacement(range(1,9),count):
            n=15+count+2*sum(p)
            if n<=31 and 5+sum(p)>=11:
                sizes.append((n,p))
                assert 5+sum(p[:-2])<=7
    print(len(sizes),"sizes and partitions with five bases outside and at least eleven overall")
    for n,p in sizes:print(n,p)
if __name__=='__main__':witness();check_cost()

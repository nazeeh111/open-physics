"""Four-field controls for collar conditioning and the square-root estimate."""
from itertools import product
from math import log, sqrt, isclose

D = range(2)
sites = list(product(D, repeat=3))
H = list(product(D, repeat=5))


def close(a,b):
    return isclose(a,b,rel_tol=3e-11,abs_tol=2e-13)


def check(raw, tilt):
    # W is a probability mass, proportional to the density wrt uniform Haar.
    w = {x:raw(x) for x in sites}
    z = sum(w.values())
    w = {x:c/z for x,c in w.items()}
    norm = sum(wx*tilt(c) for (a,j,c),wx in w.items())
    tilted = {(a,j,c):wx*tilt(c)/norm for (a,j,c),wx in w.items()}
    mj = {j:sum(tilted[a,j,c] for a,c in product(D,D)) for j in D}
    # Original two-replica law. Marginals are the tilted law, J is shared.
    def vectors(seq):
        a,b,j,c,d = seq
        return ((a,j,c),(b,j,d),(a,j,d),(b,j,c))
    def weight(seq):
        x,y,_,_ = vectors(seq)
        return tilted[x]*tilted[y]/mj[x[1]]
    assert close(sum(weight(seq) for seq in H),1)
    forward = reverse = total = pmean = f4 = 0.0
    for a,j,c in sites:
        pa = sum(tilted[a,j,d] for d in D)/mj[j]
        pc = sum(tilted[b,j,c] for b in D)/mj[j]
        p = tilted[a,j,c]/mj[j]
        q = pa*pc
        forward += mj[j]*p*log(p/q)
        reverse += mj[j]*q*log(q/p)
        total += mj[j]*abs(p-q)/2
        pred = lambda j,d: (2*j-1)*(d+2)
        px = sum(tilted[a,j,d]*pred(j,d) for d in D)/(pa*mj[j])
        qx = sum(tilted[b,j,d]*pred(j,d) for b,d in product(D,D))/mj[j]
        pmean += tilted[a,j,c]*(px-qx)**2
        f4 += tilted[a,j,c]*pred(j,c)**4
    assert pmean <= 4*sqrt(f4*total)+1e-12
    crosslog = swap = affinity = 0.0
    for seq in H:
        x,y,u,v = vectors(seq)
        ratio = w[u]*w[v]/(w[x]*w[y])
        assert close(ratio,tilted[u]*tilted[v]/(tilted[x]*tilted[y]))
        crosslog -= weight(seq)*log(ratio)
        swap += weight(seq)*max(0,1-ratio)
        affinity += weight(seq)*sqrt(ratio)
    assert close(crosslog,2*(forward+reverse))
    assert swap+1e-13 >= total and affinity<=1+1e-13
    # For each fixed replacement set, use one common random bit per link.
    # Centers can depend on all the old entries. The two repaired fields
    # generally remain dependent, but each conditional replacement is Haar.
    worst = 0
    aborts = 0
    for mask in sites:
        full = root = 0.0
        for seq in H:
            x,y,u,v = vectors(seq)
            for b in sites:
                def repair(z,h):
                    return tuple((b[k]^z[(k+1)%3]^h) if mask[k] else z[k]
                                 for k in range(3))
                u1 = repair(u,x[0]^y[2])
                v1 = repair(v,y[0]^x[2])
                r = w[u1]*w[v1]/(w[x]*w[y])
                root += weight(seq)*sqrt(r)/8
                full += weight(seq)*r/8
        assert root <= (1/norm if mask[2] else 1)+1e-12
        if not mask[2] and full>1+1e-10:
            aborts += 1
        worst = max(worst,full)
    return worst,aborts


if __name__=="__main__":
    laws = [lambda x: 1+(13*x[0]+7*x[1]+19*x[2])**2,
            lambda x: (1 if x[1] else 10**6)*(7 if x[0]==x[2] else 1),
            lambda x: (1 if x[1] else 10**5)*(23 if x[1]==x[2] else 1)]
    weights = [lambda c:1, lambda c:1 if c else 1/31]
    results = [check(w,g) for w,g in product(laws,weights)]
    largest = max(r[0] for r in results)
    assert largest > 1e5
    print("6 swap, affinity, Jeffreys and prediction controls passed")
    print("48 masks passed for square-root moments including translated tilts")
    print(sum(r[1] for r in results), "unweighted or disjoint-tilt first moments exceed one")
    print("Largest unrestricted first moment",round(largest,3))

"""Global graph tests using compression of single blocks, with exact cost intervals.

A block has no chosen origin. Polarization on each coordinate circle
permits a maximizer of its internal weight to be a three-dimensional
order ideal. This is a bound for one block. A matching tiling is checked
separately. See sampling.tex.
"""
from itertools import product
from collections import Counter
from spherical import P,Box,integer,weights

GAP = 48*P//10000  # uniform per-site margin for a noncube

if not __debug__:
    raise RuntimeError('Use assertions')


def layers(cap,previous=None):
    """Part of an order ideal on one slice, encoded by row lengths."""
    if previous is None:
        previous = (cap,)*cap
    def rows(prefix,total):
        if prefix:
            yield prefix,total
        if len(prefix)<len(previous):
            limit = min(cap-total,previous[len(prefix)],prefix[-1] if prefix else cap)
            for t in range(1,limit+1):
                yield from rows(prefix+(t,),total+t)
    yield from rows((),0)


def ideals(size,side):
    """Unique list of slices. Histories with a common first slice share its construction."""
    def add(prefix,lim,prev):
        for layer,cost in layers(lim,prev):
            got = prefix + (layer,)
            yield got,size-lim+cost
            if cost<lim and len(got)<side:
                yield from add(got,lim-cost,layer)
    yield from add((),size,(side,)*side)


def location(k):
    return (k+1)//2 if k%2 else -k//2


def points(ideal):
    return [(location(x),location(y),location(z))
            for x,layer in enumerate(ideal) for y,row in enumerate(layer)
            for z in range(row)]


def offset(a,b,side):
    v = tuple(abs(i-j) for i,j in zip(a,b))
    return tuple(sorted(min(d,side-d) for d in v))


def check_order(table,J):
    assert J%2==0
    for t in product(range(J//2+1),repeat=3):
        key = tuple(sorted(t))
        for i in range(3):
            if t[i]>=J//2:
                continue
            high = tuple(sorted(v+(i==j) for j,v in enumerate(t)))
            if high in table:
                assert table[key].l > table[high].u


def local_test(side,cap,price,times):
    """times is a list of (2t/h, 3/t) integer pairs."""
    tables = [weights(R) for R,w in times]
    assert all(R < side//2 for R,w in times)
    for table in tables:
        check_order(table,side)
    # The price alone is at least six above this rough cutoff.
    top = min(side**3,(price*cap-1)//(price-6))
    assert top>=cap and side==8 and cap==8
    # A cube of eight vertices tiles this torus. For each larger
    # size use three coordinate projections and the six face neighbors.
    cube = list(product((0,1),repeat=3))
    def target(tb,w):
        return w*(1-sum(tb[offset(a,b,side)] for a in cube for b in cube)/8)
    ceiling = [target(tb,w) for tb,(_,w) in zip(tables,times)]
    assert all(c.u+GAP<6*P for c in ceiling)
    for table,(_,w) in zip(tables,times):
        # Last compression step into a cube. Count both orders of one pair.
        face = table[0,0,1]
        for off in ((0,0,2),(0,1,1)):
            diff = face - table.get(off,integer(0))
            assert (2*w*diff/8).l > GAP
    def excluded(k):
        a = 1
        while (a+1)**3<=27*k*k:
            a+=1
        if a**3<27*k*k:
            a+=1
        assert (a-1)**3 < 27*k*k <= a**3
        directed = 2*max(0,a-3*(k//side))
        for j,(R,w) in enumerate(times):
            low = (w*directed*tables[j][0,0,1]+price*max(0,k-cap))/k
            if low.l<=ceiling[j].u+GAP:
                return False
        return True
    maximum = max(k for k in range(1,top+1) if not excluded(k))
    # One enumeration for all even side lengths >= side. The least
    # side accommodating an ideal gives the largest possible pair weights.
    # No positive folded offsets coincide for this choice of side.
    zeros = integer(0)
    best = [{} for _ in times]
    counts = Counter()
    for ideal,k in ideals(maximum,maximum):
        counts[k] += 1
        # Let an axis permutation put side extents in decreasing order.
        if not len(ideal)>=len(ideal[0])>=ideal[0][0]:
            continue
        sites = points(ideal)
        assert len(sites)==k
        J = max(side,2*((1+len(ideal))//2))
        hist = Counter(offset(a,b,J) for j,a in enumerate(sites) for b in sites[:j])
        for j,(R,w) in enumerate(times):
            tab = tables[j]
            total = k*tab[0,0,0]+2*sum(value*tab.get(c,zeros) for c,value in hist.items())
            cost = (w*(k-total)+price*max(0,k-cap))/k
            if ideal!=((2,2),(2,2)):
                assert cost.l > ceiling[j].u+GAP,(R,k,ideal,cost.bounds(),ceiling[j].bounds())
            save = best[j].get(k)
            if save is None or cost.u < save[0].u:
                rep = ideal
            else:
                rep = save[1]
            if save:
                cost = Box(min(save[0].l,cost.l),min(save[0].u,cost.u))
            best[j][k] = cost,rep
    print('least even side',side,'cap',cap,'price',price,'maximum size tested',maximum,
          'ideals',sum(counts.values()),flush=True)
    print('counts',[counts[i] for i in range(1,maximum+1)])
    for j,(R,w) in enumerate(times):
        opt = min((v[0].u,k) for k,v in best[j].items())[1]
        score,shape = best[j][opt]
        assert score.u < 6*P and score.l>0 and score.u-score.l<10**17
        assert all(score.u < v[0].l for k,v in best[j].items() if k!=opt)
        assert opt==8 and shape==((2,2),(2,2)) and score.intersects(ceiling[j])
        print('R',R,'best',score.bounds(),'size',opt,'shape',shape,flush=True)
        print('lowest competing size bound x10^16',min((v[0].l//10**40,k) for k,v in best[j].items() if k!=opt))
    print("Every noncube has average cost at least 0.0048 above the optimum.")
    return best


if __name__ == '__main__':
    local_test(8,8,8,[(1,12),(3,4)])

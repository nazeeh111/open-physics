"""Rational tests for binary thresholds, reflection, and shell martingales."""
from fractions import Fraction as Q
from itertools import permutations, product


def avg(values):
    values = list(values)
    return sum(values, Q(0))/len(values)


def coarea():
    f = [-8,-4,-1,1,5,7]
    var = avg(x*x for x in f)
    cases = 0
    for g in permutations(f):
        c = avg(x*y for x,y in zip(f,g))/var
        if c < 0:
            g = [-y for y in g]
            c = -c
        both = sorted(f+list(g))
        b = Q(both[5]+both[6],2)
        S = q = total = Q(0)
        for sign in (-1,1):
            u = [max(0,sign*(x-b)) for x in f]
            v = [max(0,sign*(y-b)) for y in g]
            S += avg(x*x+y*y for x,y in zip(u,v))
            q += avg((x-y)**2 for x,y in zip(u,v))
            points = sorted(set([0]+[x*x for x in u+v]))
            area = Q(0)
            for k,k1 in zip(points,points[1:]):
                A = [x*x>k for x in u]
                B = [y*y>k for y in v]
                assert avg(A)+avg(B)<=1
                area += (k1-k)*avg(x!=y for x,y in zip(A,B))
            assert area == avg(abs(x*x-y*y) for x,y in zip(u,v))
            total += area
        assert S == 2*var+2*b*b
        assert q <= 2*var*(1-c)
        assert total**2 <= q*(2*S-q) <= (1-c*c)*S*S
        cases += 1
    # A perfectly shared bit may be invisible after the cutoff.
    for n in range(5,55):
        bits = [(0,0),(1,0),(0,1),(1,1)]
        sizes = [Q(0),Q(n-1,n),Q(1,n),Q(1)]
        quotients = []
        for i,j in product(range(4), repeat=2):
            qsum = sizes[i]+sizes[j]
            if Q(3,n) <= qsum <= 1:
                disagreement = (Q(n-1,n)*(bits[i][0]!=bits[j][0])
                               +Q(1,n)*(bits[i][1]!=bits[j][1]))
                quotients.append(disagreement/qsum)
        assert min(quotients) == 1
    return cases


def martingale():
    tests = 0
    for n in range(3,9):
        size = 2**n
        sample = [Q((j*37+19)%47,11) for j in range(size)]
        mean = avg(sample)
        history = []
        for k in range(n):
            width = 2**k
            rows = [avg(sample[j:j+width])-mean for j in range(0,size,width)]
            history.append([rows[j//width] for j in range(size)])
        norm = [avg(x*x for x in row) for row in history]
        for j in range(n):
            for k in range(j+1,n):
                pair = avg(x*y for x,y in zip(history[j],history[k]))
                assert pair == norm[k] < norm[j]
                maxdiff = [max(abs(row[i]-history[k][i])
                               for row in history[j:k+1]) for i in range(size)]
                assert avg(x*x for x in maxdiff)<=4*(norm[j]-norm[k])
                base = sorted(history[k])[size//2]
                for sign in (-1,1):
                    for i,e in enumerate(maxdiff):
                        vals = [max(0,sign*(row[i]-base)) for row in history[j:k+1]]
                        assert max(vals)**2-min(vals)**2<=4*vals[-1]*e+e**2
                tests += 1
    return tests


def reflection():
    cases = 0
    for t,h in ((t,h) for t in range(1,100) for h in range(1,t+1)):
        l = h//16
        plane = 8-t
        source = -3*t
        assert 2*(plane-source)==4*t+16
        assert 10+l-source<=4*t+16
        assert 10-(t+1)-plane==1
        assert l+Q(1,8)<h
        if t>=2:
            assert 3*l*l*4 <= (t-1)**2
        a = Q(7,8)
        phased = (1+a**l)/2
        B = a**(4*t+16)*phased**2
        assert a**(10+l-source)*phased**2 >= B > 0
        assert -B<0
        cases += 1
    return cases


if __name__ == "__main__":
    print(coarea(), "two-sign coarea controls and 50 rare-bit failures")
    print(martingale(), "reverse martingale pair and maximum controls")
    print(reflection(), "timing and reflection sign controls")

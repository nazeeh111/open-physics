"""Exact rational games for the simultaneous endpoint argument.

Given one scalar reserve coordinate common in expectation to every label,
compute the mixed payoff from its upper concave envelopes. Independently
construct one antisymmetric array of linear prices that bounds every pure
payoff with equality in the minimax optimum. The finite scalar game tests
the payoff orientation and order of quantifiers. It does not assert that
these prices are the occurrence weights of the manuscript.
"""
from fractions import Fraction as F
from itertools import combinations, product


def need(v,context):
    if not v:
        raise ArithmeticError(context)


def base(k):
    return [F(j,2*k) for j in range(k)]


def signed(k,c):
    return [F(c,k)-1 if j<c else max(F(c,k),F(j,2*k)) for j in range(k)]


def one(k,c):
    return sum(map(max,base(k),signed(k,c)))


def value(points,m):
    best=max(y for x,y in points if x==m)
    for (x,y),(z,v) in combinations(points,2):
        if x<m<z:
            best=max(best,((m-x)*v+(z-m)*y)/(z-x))
    return best


def game(k,a,c,coords):
    # Left endpoint, interior candidates, right endpoint in this order.
    pay=list(zip(signed(k,a),*([base(k)]*(len(coords)-2)),signed(k,c)))
    rows=[list(zip(coords,p)) for p in pay]
    vals={m:[value(p,m) for p in rows] for m in coords}
    m=max(vals,key=lambda t:sum(vals[t]))
    answer=sum(vals[m])
    # Supergradients at m. The sum of the intervals contains zero.
    bounds=[]
    for row,v in zip(rows,vals[m]):
        lo=max([(y-v)/(x-m) for x,y in row if x>m]+[F(-10**12)])
        hi=min([(y-v)/(x-m) for x,y in row if x<m]+[F(10**12)])
        need(lo<=hi,'concave slope')
        bounds.append((lo,hi))
    # Use bounded representatives for the two possible infinite ends.
    slopes=[max(lo,min(hi,F(0))) for lo,hi in bounds]
    d=-sum(slopes)
    for j,(lo,hi) in enumerate(bounds):
        inc=max(lo-slopes[j],min(d,hi-slopes[j]))
        slopes[j]+=inc
        d-=inc
    need(sum(slopes)==0,'stationarity')
    W=[[v-u for v in slopes] for u in slopes]
    pure=0
    for j,row in enumerate(rows):
        correction=sum(W[j])/k
        need(correction==-slopes[j] and all(W[j][h]==-W[h][j] for h in range(k)),'skew')
        pure+=max(y+correction*x for x,y in row)
    need(pure==answer,'primal versus one pure-test certificate')
    return answer


def grid():
    games=0
    tight=0
    for k in [2,3,4,5,6,7,9,13]:
        alpha=max(one(k,c) for c in range(k))
        need(3*alpha<=k,'one threshold integral')
        if k==3:
            need(alpha==F(5,6),'alpha3')
        if k==4:
            need(alpha==F(9,8),'alpha4')
        for a,c in product(range(k),repeat=2):
            nointerior=sum(map(max,signed(k,a),signed(k,c)))
            need(nointerior<=alpha,'short case')
            for mid in [(F(1,2),),(F(1,31),F(30,31)),(F(1,2**25),F(1,4),F(3,5),1-F(1,2**25))]:
                val=game(k,a,c,(F(0),*mid,F(1)))
                need(val<=alpha,(k,a,c,mid,val))
                tight+=val==alpha
                games+=1
    k,a,c=3,1,2
    free=sum(map(max,base(k),signed(k,a),signed(k,c)))
    nointerior=sum(map(max,signed(k,a),signed(k,c)))
    priced=game(k,a,c,(F(0),F(1,2),F(1)))
    need(free==1 and nointerior==F(2,3) and priced<=F(5,6),'three-label diagnostic')
    print('exact projected games',games,'tight',tight)
    print('k=3 thresholds 1,2 independent / short / projected midpoint',free,nointerior,priced)


def variation():
    # Test admissibility with genuine small beta and nonuniform scores.
    # The division into runs permits huge integer multiplicities. Counts
    # s and the signed means are kept exact at positive and negative signs.
    cases=0
    for J in (10,100,10**6):
        for exponent in (350,700,2000):
            n=J**exponent
            for extra in (0,11):
                N=n-extra
                for fraction in (3,9,17):
                    n1=N//fraction
                    n2=N-n1
                    d=F(J**310,n)
                    B=N*d
                    beta=B/n
                    for s in (-3,0,4):
                        val1=d
                        val2=(-n1*val1+1)/n2
                        need(val2<0 and n1*val1+n2*val2==1,'high set')
                        deviation=n1*val1-n2*val2
                        need(deviation>B/J**3 and B>=J**300,'large deviation')
                        mean=F(n1-n2,N)
                        w1=F(s,N)-J**8/B*(1-mean)
                        w2=F(s,N)-J**8/B*(-1-mean)
                        need(n1*w1+n2*w2==s,'fixed total')
                        need(max(abs(w1),abs(w2))<=F(1,J**200),'box')
                        need((n1*abs(w1)+n2*abs(w2))*(d+beta)<=J**21,'weighted budget')
                        gain=n1*val1*(w1-F(s,N))+n2*val2*(w2-F(s,N))
                        need(gain<=-F(J**5,2),'signed gain')
                        cases+=1
    print('huge-multiplicity centered moves',cases)


if __name__ == "__main__":
    grid()
    variation()

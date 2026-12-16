"""Exact dyadic exponents and positive transfer cross-ratio controls."""
from fractions import Fraction as Q
from itertools import product


def step(P,Qm):
    return [[sum(P[i][k]*Qm[k][j] for k in range(len(P[0]))) for j in range(len(Qm[0]))] for i in range(len(P))]


def run():
    stats = dict(powers=0, cyclic=0, exchange=0, ground=0, trace=0, reversed=0)
    # beta=2^b, n=2^(b/100), q=2^(b/2); include the dyadic floors.
    for b in range(100,501):
        n,q = b//100,b//2
        for u in range(1,q+1):
            # base-two log rates omitting D and fixed constants
            count = -b+2*u+Q(u-q,2)
            threshold_square = -Q(b,4)+Q(u,2)
            rate = b+threshold_square+count-4*u
            assert rate >= -b + q-u
            assert count <= -Q(5*b,4)+Q(5*u,2)+Q(1,4)
            assert -Q(4*b,3)+2*u <= -Q(5*b,4)+Q(5*u,2)
            assert -Q(5*b,4)+Q(5*u,2) + Q(u,2)-4*u == -Q(5*b,4)-u
            stats["powers"] += 1
        assert 7*n <= 2*b and 3*n<=b
        assert Q(19*n,2)-Q(b,8)<=-n and 17*n-Q(b,4)<=-n
    # Uniform positivity, nonconstant stationary eigenfunction and repeated endpoints.
    for A,B,C in ((3,4,5),(5,12,13),(7,24,25)):
        psi = [Q(A,C),Q(B,C)]
        for m in range(1,14):
            t = Q(1,2**m)
            P = [[t*(i==j)+(1-t)*psi[i]*psi[j] for j in range(2)] for i in range(2)]
            maximum = Q(0)
            for x,xp,y,yp in product(range(2),repeat=4):
                X,Y = (x,xp,xp),(y,yp,yp)
                direct = P[x][y]*P[xp][yp]**2
                crossed = P[x][yp]*P[xp][y]*P[xp][yp]
                maximum = max(maximum,direct/crossed)
                for sign in (-1,1):
                    v = Q(1)
                    for i in range(3):
                        v *= P[X[i]][Y[(i+sign)%3]]
                    assert v==crossed
                    stats["cyclic"] += 1
                stats["exchange"] += direct!=crossed
            for x,y in product(range(2),repeat=2):
                c = P[x][y]/(psi[x]*psi[y])
                assert 1/maximum <= c <= maximum
                stats["ground"] += 1
    P = [[Q(4,5),Q(1,5)],[Q(1,5),Q(4,5)]]
    W = [[Q(1,4),Q(1,5)],[Q(1,7),Q(1,3)]]
    Wt = [list(row) for row in zip(*W)]
    T,wrong=step(W,Wt),step(W,W)
    M,N=T,wrong
    for k in range(1,6):
        tr = M[0][0]+M[1][1]
        stats["reversed"] += N[0][0]+N[1][1] != tr
        full = Q(0)
        for path in product(range(2),repeat=2*k):
            v = Q(1)
            for i in range(2*k):
                x,y = path[i],path[(i+1)%(2*k)]
                v *= W[x][y] if i%2==0 else W[y][x]
            full += v
        assert tr==full
        stats["trace"] += 1
        M,N=step(M,T),step(N,wrong)
    assert stats["exchange"]>0 and stats["reversed"]>0
    print(stats)


if __name__ == "__main__":
    run()

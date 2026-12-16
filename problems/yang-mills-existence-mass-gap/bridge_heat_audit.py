"""Independent heat bridge controls in an asymmetric two-state model.

Counting measure on endpoints. Quadrature and finite differences are numerical
diagnostics, not an argument about limiting Wilson estimates.
"""
from itertools import product
from math import exp, log, pi, sqrt, fsum

E = (-1., 1.)
states = range(2)

def mm(a, b):
    return [[fsum(a[i][l]*b[l][j] for l in states)
             for j in states] for i in states]

def check(beta, alpha, N):
    a = (1., alpha)
    def h(x, t):
        return sqrt(beta/(2*pi*t))*exp(-beta*x*x/(2*t))
    raw = [[a[i]*a[j]*h(E[i]-E[j], 1) for j in states] for i in states]
    d = sqrt((raw[1][1]-raw[0][0])**2 + 4*raw[0][1]**2)
    lam = .5*(raw[0][0]+raw[1][1]+d)
    psi = (sqrt(.5*(1+(raw[0][0]-raw[1][1])/d)),
           sqrt(.5*(1-(raw[0][0]-raw[1][1])/d)))
    k = [[v/lam for v in row] for row in raw]
    P = [[[1.,0.],[0.,1.]]]
    W = [2.]
    for _ in range(N):
        P.append(mm(P[-1], k))
        W.append(P[-1][0][0]+P[-1][1][1])
    def A(j,r,x):
        return P[j][r][x]/psi[r]/psi[x]
    def Q(j):
        return fsum(P[j][r][x]*P[N-j][r][x]/W[N]*log(A(j,r,x))
                    for r,x in product(states,repeat=2))
    assert Q(1)-Q(N-1) <= log(W[2]/W[N])+1.e-12
    def bridge(i,t):
        f,g = P[i], P[N-i-1]
        dz = .025
        vals = [[], [], []]
        for n in range(-400,401):
            z = n*dz
            front = [a[x]*h(z-E[x], t) for x in states]
            back = [a[x]*h(z-E[x], 1-t) for x in states]
            b = fsum(front[x]*psi[x] for x in states)
            mb = fsum(front[x]*psi[x]*E[x] for x in states)/b
            for r in states:
                fr = fsum(front[x]*f[r][x] for x in states)
                gr = fsum(back[x]*g[r][x] for x in states)
                mf = fsum(front[x]*f[r][x]*E[x] for x in states)/fr
                den = dz*fr*gr/(lam*W[N])
                vals[0].append(den)
                vals[1].append(den*log(fr/(psi[r]*b)))
                vals[2].append(den*(beta*(mf-mb)/t)**2)
        mass,q,score = map(fsum,vals)
        assert abs(mass-1.) < 1.e-11
        return q,score
    scores = badfactor = cmi = strict = 0
    for i in (1,2,N-2):
        for t in (.32,.47,.65):
            delta=1.e-5
            q,score = bridge(i,t)
            qp,qm = bridge(i,t+delta)[0], bridge(i,t-delta)[0]
            slope = beta*(qm-qp)/delta
            assert abs(slope-score) < 8.e-9
            assert Q(i+1)-1.e-12 <= q <= Q(i)+1.e-12
            scores += 1
            badfactor += abs(slope*.5-score)>1.e-6
    for i in range(1, N-1):
        for j in range(i+1,N):
            p = {(r,x,y):P[i][r][x]*P[j-i][x][y]*P[N-j][y][r]/W[N]
                 for r,x,y in product(states, repeat=3)}
            cl = drift = 0.
            for (r,x,y),v in p.items():
                py=sum(p[s,b,y] for s,b in product(states,repeat=2))
                cy=sum(p[s,x,y] for s in states)/py
                cyr=v/sum(p[r,b,y] for b in states)
                ref=P[j-i][x][y]*psi[x]/psi[y]
                assert abs(cyr/ref-A(i,r,x)/A(j,r,y)) <= 1.e-10
                cl += v*log(cyr/cy)
                drift += v*log(cy/ref)
            assert abs(cl+drift-(Q(i)-Q(j))) <= 1.e-10
            assert min(cl,drift) >= -1.e-10
            cmi += 1
            strict += drift > 1.e-6
    return scores, badfactor, cmi, strict

result = tuple(map(sum,zip(*(check(*opts) for opts in
    product((.63,1.03,1.37),(.68,.91,1.08),(6,9))))))
for label,k in zip(("heat scores", "wrong half factors rejected",
                    "conditional informations", "strict entropy remainder"), result):
    print(label,k)
assert result[1] and result[3]

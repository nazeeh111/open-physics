"""Independent controls for Sections 5 and 6 of posterior-information.
All arithmetic uses Python integers or fractions. No external packages.
"""
from fractions import Fraction as Q
from itertools import product


class Poly(dict):
    """Bivariate polynomials over the integers."""
    def __add__(self, other):
        other = number(other)
        p = Poly(self)
        for k, x in other.items():
            p[k] = p.get(k, 0) + x
        return p

    __radd__ = __add__

    def __mul__(self, other):
        other = number(other)
        p = Poly()
        for (a,b), x in self.items():
            for (c,d), y in other.items():
                k = a+c, b+d
                p[k] = p.get(k, 0) + x*y
        return p

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + (-1) * other

    def __rsub__(self, other):
        return (-1) * self + other

    def derivative(self, i):
        return Poly({(a-(i==0), b-(i==1)): x*(a,b)[i]
                     for (a,b), x in self.items() if (a,b)[i] > 0})

    def integral(self):
        return sum(Q(x, (a+1)*(b+1)) for (a,b), x in self.items())


def number(v):
    return v if isinstance(v, Poly) else Poly({(0,0): v})


def neumann():
    x, y = Poly({(1,0):1}), Poly({(0,1):1})
    pairs = list(product(range(2), repeat=2))
    cases = 0
    for a, b, w in product([2,3,4], [1,2], [(1,2), (2,5), (5,1)]):
        # density h^2, potential Phi = -2 log h. Positive h on [0,1]^2.
        h = 15-a*x*x-b*x*y-3*y*y
        assert 15-a-b-3 > 0 and 12*a>b*b
        # v and its Neumann flux in the coordinate-normal directions.
        v = (1+3*x*x-2*x*x*x)*(1+3*y*y-2*y*y*y)
        v1 = [v.derivative(i) for i in range(2)]
        h1 = [h.derivative(i) for i in range(2)]
        v2 = {(i,j): v1[i].derivative(j) for i,j in pairs}
        phi2 = {(i,j): 2*(h1[i]*h1[j]-h*h1[i].derivative(j))
                for i,j in pairs}   # h^2 Phi_ij
        L = [-1*h*v2[i,i]-2*h1[i]*v1[i] for i in range(2)]  # h L_i v
        lhs = (sum(L)*sum(w[i]**2 * L[i] for i in range(2))).integral()
        hessv = sum(w[i]**2*(h*h*v2[i,j]*v2[i,j]).integral()
                    for i,j in pairs)
        cross = {(i,j):(v1[i]*v1[j]*phi2[i,j]).integral() for i,j in pairs}
        rhs = hessv + sum(w[i]**2*cross[i,j] for i,j in pairs)
        wrong = hessv + sum(w[i]*w[j]*cross[i,j] for i,j in pairs)
        assert lhs == rhs > wrong
        cases += 1
    return cases


def replica():
    signs = (-1,1)
    keys = list(product(signs, repeat=2))
    configs = list(product(signs, (-1,1,0), (-1,1,0), signs))
    cases = 0
    for observed, coupling, ratio in product(signs, (0,1,4,7), (49,99,199)):
        epsilon = Q(coupling, 1000)
        def bond(x, a):
            if a == 0:
                return Q(1,10**5)
            return ratio if a == x else 1
        # Endpoints x,z. Free a,b are regular when nonzero in both copies.
        # On the bad complement the comparison uses probability only.
        def weight(x,a,b,z):
            return bond(observed*x,a) * (1+epsilon*a*b) * bond(z,b)
        q = {s: weight(*s) for s in configs}
        norm = sum(q.values())
        q = {s:v/norm for s,v in q.items()}
        good = [s for s in configs if s[1]*s[2]]
        G = {(x,z):sum(q[s] for s in good if (s[0],s[3])==(x,z))
             for x,z in keys}
        J = {(x,z):sum(q[s] for s in configs if (s[0],s[3])==(x,z))
             for x,z in keys}
        def affinity_variation(M):
            return sum(abs(M[x,z]*M[y,w]-M[y,z]*M[x,w])
                       for (x,z),(y,w) in product(keys,repeat=2))/2
        bad = 1-sum(G.values())**2
        integrated = affinity_variation(G)
        raw = sum(abs(q[x,a,b,z]*q[y,c,d,w] - q[y,a,b,z]*q[x,c,d,w])
                  for (x,a,b,z),(y,c,d,w) in product(good,repeat=2))/2
        product_tv = sum(abs(J[x,z]-sum(J[x,t] for t in signs)
                             *sum(J[u,z] for u in signs))
                         for x,z in keys)/2
        ratio_bound = ((1+epsilon)/(1-epsilon))**2
        assert all(G[x,z]*G[y,w] <= ratio_bound*G[x,w]*G[y,z]
                   for (x,z),(y,w) in product(keys,repeat=2))
        assert raw > Q(2,5)
        assert product_tv <= bad + integrated
        assert integrated <= (ratio_bound-1)/2
        if epsilon == 0:
            assert integrated == product_tv == 0
        else:
            assert product_tv > 0
        cases += 1
    return cases


if __name__ == "__main__":
    print(neumann(), "weighted Neumann identities with a wrong-weight control")
    print(replica(), "two-replica laws with an unintegrated-swap control")

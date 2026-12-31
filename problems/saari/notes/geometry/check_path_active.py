"""Exact integer polynomial calculations in path-active.md."""
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

_, a, c, r, h, b = ring("a,c,r,h,b", ZZ)


def mul(X,Y):
    return [[sum(x*y for x,y in zip(u,v)) for v in zip(*Y)] for u in X]


def tr(W):
    return sum(W[i][i] for i in range(3))


l = a*h*h+c*r
d = (1+h+b)*l+2*c*r*b  # l times the scalar d in the text
T = [[a*r*(1+r*(1-c)),a*r,a*c*r],[a*r,r,c*r],[a*c*r,c*r,c*(r+1-a)]]
j, q, w = a*c*h*h, -l, a*c*r
G = [[0,j,q],[j,0,w],[q,w,0]]
adj = [[-w*w,q*w,j*w],[q*w,-q*q,j*q],[j*w,j*q,-j*j]]
H = [[0,j*d,q*l*(b+h)],[0,0,w*l*b],[q*l,w*(d-3*b*l),0]]
det = 2*j*q*w
assert mul(G,adj) == [[det,0,0],[0,det,0],[0,0,det]]
assert tr(mul(T,G)) == 0 and tr(mul(T,H)) == 0
assert w*(3*H[1][0]+H[0][1]) == j*(3*H[1][2]+H[2][1])
Z = mul(list(zip(*H)), mul(adj,H))
assert j*Z[2][2] == r*w*Z[0][0]
TZ, TH = mul(T,Z), mul(T,H)
J, K, B, S = (1+r)*l-a*c*r*(h+1)**2, c*r-a*h, a*c*h*r*b, 1-a+r*(1-c)
assert tr(TZ) == -a**2*c**2*h**2*r*l**2*(J*l**2-2*K*B*l+B**2)
assert tr(mul(mul(T,G),TZ))-det*tr(mul(TH,TH)) == 2*a**3*c**3*h**3*r**2*l**3*S*(J*l-K*B)
assert J-K**2 == S*l
print("PASS all active middle force identities over the integer polynomial ring")

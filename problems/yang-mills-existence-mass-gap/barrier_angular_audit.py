"""Quadrant normal derivative, Chebyshev moments and independent PV checks."""
from fractions import Fraction as F
from math import comb, atan, atanh, sin, cos, sqrt, pi, fsum, isclose

coeffs = [17835,5548,2068,1172,604,387,210,135,67,40,14,7]
weights = {1: 1-F(sum(coeffs),10**6)}
for j,c in enumerate(coeffs,1):
    for n in (8*j-1,8*j+1):
        weights[n] = F(c,2*10**6)
assert sum(weights.values()) == 1
tail = sum(n*w for n,w in weights.items() if n>1)
assert tail==F(391648,10**6)
assert F(7,5)*weights[1]>2*tail
assert 301**2500>4096*300**2500
delta=F(1,4096)
alpha=F(1,2500)
upper = (1-F(10,7)*delta)*((1-alpha)*F(-43,10000)+alpha)+F(1,300)+F(10,7)*delta
assert upper<0

# Check D*(T_even,s)=U_{k-1}(sqrt(s))/sqrt(s) exactly by monomial
# expansion, independently of the trigonometric recurrence.
def next_polynomial(x,y):
    return [2*(y[j-1] if j else 0)-(x[j] if j<len(x) else 0) for j in range(len(y)+1)]

T=[[1],[0,1]]
U=[[1],[0,2]]
for _ in range(97):
    for poly in (T,U):
        poly.append(next_polynomial(*poly[-2:]))
moments=[F(comb(2*j,j),4**j) for j in range(50)]
for k in range(2,99,2):
    p=T[k][::2]
    divided=[sum(p[h]*moments[h-j-1] for h in range(j+1,len(p)))
             for j in range(len(p)-1)]
    assert divided==U[k-1][1::2]
q={}
for n,w in weights.items():
    for j,a in ((n-1,n-1),(n+1,-(n+1))):
        q[j]=q.get(j,0)+w*a/2
assert q[0]==0

# Principal values by subtracting the pole before quadrature. The two
# terms of J_0 can be evaluated on [0,pi/2] with s=cos(theta)^2.
def dvalues(phi):
    p=sum(float(w)*n*sin(n*phi)/sin(phi) for n,w in weights.items())
    qv=sum(float(w)*cos(n*phi) for n,w in q.items())
    return p,qv

def principal(theta,nodes=4096):
    a=cos(theta)
    s=a*a
    nu=sin(theta)
    ps,qs=dvalues(theta)
    L=1-pi*a/2*sum(float(w)*(n*nu*cos(n*theta)+a*sin(n*theta)) for n,w in weights.items())
    h=pi/(2*nodes)
    qvals=[]
    pvals=[]
    for i in range(nodes):
        phi=h*(i+.5)
        p,qv=dvalues(phi)
        den=s-cos(phi)**2
        qvals.append((qv-qs)/den)
        pvals.append((p-ps)*sin(phi)/den)
    J=(1-s)*(1-s*(ps*atanh(a)/a+h*fsum(pvals)))
    Ldirect=1-s*nu*h*fsum(qvals)
    assert isclose(L,Ldirect,abs_tol=1e-8)
    assert L<=1
    return J

for theta in [atan(.02),.045,.081,.124,.223,.329,pi/8,pi/4-atan(.02),pi/4-.01,pi/4]:
    J=principal(theta)
    assert J < -.0042
for a in (F(71,100),F(3,4),F(11,13),F(19,20),F(49,50)):
    k=1-delta/a
    def diff(y):
        return (a-delta)*delta/((a+y-2*delta)*(a+y))
    for y in (delta,F(1,3),F(1,2),F(9,10),F(1),F(2),F(11)):
        g=(a-delta)**2/((a-delta)**2-(y-delta)**2)
        assert g-k*a*a/(a*a-y*y)==diff(y)>diff(y+1)>0
print("49 exact D* identities, 10 PV comparisons, 35 exact shifted kernels,",
      "L<=1 analytic bound and conditional final margin",float(upper))

"""Exact SU(2) Wilson series checks and calibration of the finite frequencies.

Unit quaternion coordinates realize the defining SU(2) representation.
Series through h^5 for each chord suffice for the action through h^8
when the first nonconstant term starts at h^3. Every coefficient through
that order is tested with integer arithmetic by keeping a factor two
per exponential. The last dispersion controls use floating point.
"""
from itertools import combinations, product
from math import asinh, cos, exp, log, pi, sin, sqrt

I=(1,0,0,0)
Z=(0,0,0,0)
def add(x,y):
    return tuple(a+b for a,b in zip(x,y))
def scale(t,x):
    return tuple(t*a for a in x)
def sub(x,y):
    return add(x,scale(-1,y))
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def norm2(x):
    return dot(x,x)
def mul(x,y):
    a,b,c,d=x
    u,v,w,z=y
    return (a*u-b*v-c*w-d*z,a*v+b*u+c*z-d*w,
            a*w-b*z+c*u+d*v,a*z+b*w-c*v+d*u)
def twice_exp(a,b):
    # 2 exp(h² a + h³ b) modulo h^6.
    return [scale(2,I),Z,scale(2,a),scale(2,b),
            mul(a,a),add(mul(a,b),mul(b,a))]
def multiply(p,q):
    r=[Z]*6
    for i,x in enumerate(p):
        if x==Z:continue
        for j,y in enumerate(q[:6-i]):
            if y!=Z:r[i+j]=add(r[i+j],mul(x,y))
    return r
def terms(arr):
    acc=[I]+[Z]*5
    for a,b in arr:acc=multiply(acc,twice_exp(a,b))
    assert acc[0]==scale(2**len(arr),I)
    assert acc[1]==acc[2]==Z
    x,y,z=acc[3:]
    # h^6, h^7 and h^8 coefficients of the squared chord, times 256.
    return x,y,z,(norm2(x),2*dot(x,y),norm2(y)+2*dot(x,z))

u=((0,2,-1,3),(0,0,3,4),(0,-1,1,0))
def brackets(a,b):
    return sub(mul(a,b),mul(b,a))
def shifted(x,i,n):
    return tuple((k+int(r==i))%n for r,k in enumerate(x))
def val(x,i):
    return (0,2*x[(i+1)%3]-x[i],3*i-x[(i+2)%3]**2,
            (x[0]*x[1]+2*x[2]+i)%5)
plaquettes=0
for n in (3,4,5):
    totals={}
    for sign_u,sign_v in product((-1,1),repeat=2):
        P=[0,0,0]
        for x in product(range(n),repeat=3):
            for i,j in combinations(range(3),2):
                a=scale(sign_u,u[i]); b=scale(sign_u,u[j])
                aa=scale(sign_v,val(x,i)); bb=scale(sign_v,val(shifted(x,i,n),j))
                cc=scale(sign_v,val(shifted(x,j,n),i)); dd=scale(sign_v,val(x,j))
                arr=[(a,aa),(b,bb),(scale(-1,a),scale(-1,cc)),(scale(-1,b),scale(-1,dd))]
                c3,c4,c5,v=terms(arr)
                assert c3==scale(16,sub(add(aa,bb),add(cc,dd)))
                assert c4==scale(16,brackets(a,b))
                P=[v0+v1 for v0,v1 in zip(P,v)]
                plaquettes+=1
        assert P[1]==0
        totals[(sign_u,sign_v)]=P
    target=256*n**3*sum(norm2(brackets(u[i],u[j])) for i,j in combinations(range(3),2))
    assert totals[(1,1)][2]+totals[(-1,1)][2]==2*target
    assert totals[(1,1)]==totals[(1,-1)]
    assert totals[(-1,1)]==totals[(-1,-1)]
print(plaquettes,"exact noncommuting plaquette expansions; harmonic curl term cancels")

# The log Haar Jacobian of the rooted slice has no invariant linear term.
# Check the kinetic cubic directly. A joint adjoint average of b,c suffices
# for the b² term, joint sign reversal for the mixed d,b term.
axis=((0,1,0,0),(0,0,1,0),(0,0,0,1))
def root(y,d,b,c):
    a=[(y,d),(Z,c),(scale(-1,y),Z),(Z,scale(-1,b))]
    x,v,_,co=terms(a)
    assert x==scale(16,sub(add(d,c),b))
    assert v[0]==0
    assert co[1]==0
    return co[2]
kcount=0
for y,d in product(u,u):
    assert root(y,d,Z,Z)==0
    for b,c in product(axis,repeat=2):
        for weight in (-1,0,1,2):
            def orient(q,signs):
                return (0,)+tuple(z*s for z,s in zip(q[1:],signs))
            v=0
            for signs in product((-1,1),repeat=3):
                if signs[0]*signs[1]*signs[2]<0:continue
                for flip in (-1,1):
                    v+=root(y,d,scale(flip,orient(b,signs)),
                            scale(weight*flip,orient(c,signs)))
                    kcount+=1
            assert v==0
print(kcount,"rooted gauge kernel cubic cancellations")

# Exact Fourier multiplicity versus the finite-radius integral floor:
# the omission of the zero term is visible at every fixed lattice.
last=0.0
for n in (3,4,5,6,8,10,12,16):
    w=sum(2*asinh(sqrt(sum(sin(pi*j/n)**2 for j in k)))
          for k in product(range(n),repeat=3))
    assert w/n**3>last
    last=w/n**3
    for hz in (0.11,0.23,0.43):
        tw=sum(2*asinh(sqrt(sin(pi*(k[0]+hz)/n)**2+
                sin(pi*k[1]/n)**2+sin(pi*k[2]/n)**2))
               for k in product(range(n),repeat=3))
        assert tw>w+1.e-10
print("24 finite-torus floating-point checks of strict twisted dispersion")

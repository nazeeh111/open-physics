"""Independent coefficient extraction for the slow clock at a maximal star."""
from sympy import symbols, Rational as q, Matrix, cancel, zeros

if not __debug__:
    raise RuntimeError("Assertions are required")

def zero(v):
    assert cancel(v)==0,cancel(v)

k,j,p,z=symbols("k j p z")
r,h,t,s,b=symbols("r h t s b")
R,H,T,f0=symbols("R H T f0",nonzero=True)
# R,H,T initially denote R0,H0,T0. Set H0=R0/f0.
H=R/f0
M=Matrix([[-q(1,2),0,q(3,4)],[0,0,-f0],[1,0,q(1,2)]])
G0=Matrix([[0,R,0],[R,H,R/2],[0,R/2,R*f0]])
assert M.T*G0+G0*M==zeros(3)
zero(M.charpoly(k).as_expr()-k*(k-1)*(k+1))
# The variables below are first variations, without assumptions on j.
rho,eta,ny,fy,ze,vj,m,jw=symbols('rho eta ny fy ze vj m jw')
f=f0*(1-3*z*r/2)
A=-q(3,4)*(1+z*(h-q(5,2)*r))
B=z*b/f0
# Columns are X,Z,Y,J,W. The derivative of the vector array is array*D.
D=Matrix([
  [-q(1,2),0,-A,-B,0],
  [0,-q(3,2),-f,-A,0],
  [1,0,q(1,2),0,0],
  [0,1,0,-q(1,2),0],
  [0,0,0,-p*R*z/(2*T),1]])
G=Matrix([
  [0,R*(1+z*r),0,3*R/2+z*eta,T*(1+z*t)],
  [0,H*(1+z*h),R/2+z*rho,3*H/2+z*ze,T*z*s/f0],
  [0,0,R*f0+z*ny,3*R/4+z*fy,-T/2+z*m],
  [0,0,0,9*H/4+z*vj,z*jw],
  [0,0,0,0,0]])
for u in range(5):
    for v in range(u):G[u,v]=G[v,u]
err=D.T*G+G*D-j*z*G.diff(z)
assert err.subs(z,0)==zeros(5)
L=err.diff(z).subs(z,0)
# Tangency to the rank-three locus on two kernel vectors of G(0).
K=Matrix.vstack(-G0.inv()*G[:3,3:].subs(z,0),Matrix.eye(2))
assert G.subs(z,0)*K==zeros(5,2)
KK=K.T*G.diff(z)*K

def assign(expr,w):
    coeff=expr.diff(w)
    assert coeff!=0
    return cancel(-expr.subs(w,0)/coeff)

choices={}
def equation(w,expr,answer):
    choices[w]=assign(expr.subs(choices,simultaneous=True),w)
    zero(choices[w]-answer.subs(choices,simultaneous=True))
    for key in list(choices):
        if key!=w:choices[key]=cancel(choices[key].subs(w,choices[w]))

equation(ny,L[0,2],-R*f0*r/2)
equation(rho,L[2,2],(j+2)*R*r/4)
equation(eta,L[0,1],3*(j+2)*R*r/4)
equation(ze,L[1,1],(3+j)*H*h/2)
equation(vj,KK[0,0],(9+6*j)*H*h/4)
equation(m,L[0,4],(j-q(1,2))*T*t)
equation(jw,L[1,4],(j+q(1,2))*T*s/f0)
equation(h,h-3*r/2-2*p,2*p+3*r/2)
equation(r,L[0,3]-L[1,2],3*p/((1+j)*(2+j)))
equation(s,L[2,4],(2*j-j**2)*t+3*(h-5*r/2)/4)
equation(t,KK[1,1],-p/(2*j*(1-j))+3*p/(4*j*(1+j)*(2+j)))
# Substitute the now determined t into s.
choices[s]=cancel(choices[s].subs(t,choices[t]))
b1=assign(L[3,4].subs(choices,simultaneous=True),b)
b2=assign(L[1,3].subs(choices,simultaneous=True),b)
zero(b1-((1-j**2)*s).subs(choices))
zero(b2-((q(3,4)-j-j*j/2)*h-15*r/8).subs(choices))
for w,val in zip((r,h,t,s),[q(16,15),q(18,5),-q(8,5),0]):
    zero(choices[w].subs(j,q(1,4))-val*p)
zero(b1.subs(j,q(1,4)))
zero(b2.subs(j,q(1,4))+5*p/16)
print("PASS five-vector Gram system. Forced b/p equals both 0 and -5/16")

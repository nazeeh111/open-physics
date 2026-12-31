"""Symbolic elimination in star-fast.md, including the slope inequality."""
import sympy as s
if not __debug__:
    raise RuntimeError("Assertions are required")

def zero(v):
    assert s.cancel(v)==0, s.factor(v)

a,j,d,k,y=s.symbols("a j d k y")
A,B=-a,2+a
F=lambda x:x*(x-s.Rational(3,2))
l,r=-F(A),-F(B)
E1,E2=F(A+j)+r,F(B+j)+l
M=s.Matrix([[F(A+j)-r/2,-3*l/2],[-3*r/2,F(B+j)-l/2]])
N=s.Matrix([[F(A+j)-l/2,-3*l/2],[-3*r/2,F(B+j)-r/2]])
zero(M.det()+(j-1)*(2*j+1)*(-2*j**2-3*j+2*(a+1)**2)/4)
zero(N.det()+j*(2*j+3)*(-2*j**2+j+2*(a+1)**2+1)/4)
zero(E1-(j-2-2*a)*(j+s.Rational(1,2)))
zero(E2-(j+2+2*a)*(j+s.Rational(1,2)))
disc=(-16*(1+y)**2/(8*(y-1))-2*(1-3*y))**2-4*k*(2+k)*y*(3-y)**2
zero(disc+4*y*(y-3)**2*(k*y-k-2)*(k*y-k+2*y)/(y-1)**2)
for amp,fac in [(2*d,d),(2*d+s.Rational(3,2),d+3)]:
    f=E1*E2-3*r*E2/2-l*E1
    zero(f.subs({j:1+d,a:amp})-3*fac*(d+1)**2*(2*d+3)/2)
P,Q=s.symbols("P Q")
b,c=-(2*a+3),2*a+1
S=s.expand(r*b+l*c)
zero(E1.subs(j,1)*b-3*S/2)
zero(E2.subs(j,1)*c-3*S/2)
i,h=[s.factor(v)for v in N.subs(j,1).inv()*s.Matrix([3*P*c/2,3*Q*b/2])]
V=2*(i+h)*S+b*b*Q+c*c*P
T=r*b*h+l*c*i
S2=s.Rational(3,4)*V-T
L12=-3*(S2+T)/2+15*V/8
m=-L12+3*S*i/2+3*b*(r*(i+h)+Q*b)/2
n=-L12+3*S*h/2+3*c*(l*(i+h)+P*c)/2
C=s.together((S2*E1*E2-r*m*E2-l*n*E1).subs(j,2))
C1=(2*a+1)**2*(6*a**2+22*a+19)
C2=(2*a+3)**2*(6*a**2+2*a-1)
zero(C+15*(C1*P+C2*Q)/(2*(a+1)**2))
zero((2*r/l-1)*C2-C1-4*(a+1)*(4*a**3+6*a**2-3*a-3)/a)
t,H,q=s.symbols('t H q')
G=t**2
z=H**2
R=q+1
x,y,w=(1/(s.I*H),(1-s.I*H*t)/(t+s.I*H),(-1-s.I*H*t)/(t-s.I*H))
P0=H*(3+z*G+2*G-R*(G+z))/(1+z*G)
Q0=(R*(G+z+2*z*(1+G))-1-z*G)/(H*(G+z))
zero((x*y+x*w+y*w+R)/(x*y*w)-s.I*P0)
zero((x+y+w)*R+x*y*w+s.I*Q0)
zero((Q0-(1+2*q)*P0)*H*(G+z)*(1+z*G)-
     ((G-1)*(1-z)**3+q*(1-z)**2*(G+3*z-2*G*z)+2*q*q*z*(G+z)**2))
print('PASS frequency determinants, exterior and mixed compatibility, slope signs')

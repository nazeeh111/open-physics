"""Exact Gram recursion for a leading four-body star."""
from sympy import Matrix, Rational as Q, symbols, factor, simplify, eye, zeros, expand, together
def clean(x):
    return x.applyfunc(factor) if hasattr(x,'applyfunc') else factor(x)
def cov(A,Q,sg=1):
    return A.T*Q+sg*Q*A
def proj(T): return [factor(T[0,0]+2*T[1,2]),factor(T[1,1]+2*T[0,2]),factor(2*T[0,1]+T[2,2])]
class Star:
 def __init__(self,d):
    self.d=d
    self.k=k=d+1
    self.c=c=d*(d+2)/4
    self.r=r=9+2/c
    self.Q={0:Matrix([[1,0,0],[0,0,-Q(1,2)],[0,-Q(1,2),0]])}
    self.H={0:clean(-cov(self.Bmat(1),self.Q[0],-1)/k)}
    self.f={}
    self.delta=clean(Matrix(3,3,lambda i,j:self.Bmat(1)[i,i]-self.Bmat(1)[j,j]))
    self.b={}
 def Bmat(self,x,y=0,z=0):
    r=self.r
    return -self.c*Matrix([[x,y,r*z],[z,x,r*y],[y,z,r*x]])
 def data(self,t,bs):
    w=t-self.k
    F=zeros(3); V=zeros(3)
    for i,B in bs.items():
        j=t-i
        if j not in self.Q: continue
        F+=cov(B,self.Q[j],-1)
        V+=(2*w-i)*cov(B,self.Q[j])+cov(B,self.H[j],-1)
    F=clean(F); V=clean(V)
    l=[-self.c,-self.c,-self.c*self.r]
    a=Matrix(3,3,lambda i,j:factor(-(V[i,j]*w+self.delta[i,j]*F[i,j])/(w*w*(w*w-1+2*l[i]+2*l[j])+self.delta[i,j]**2)))
    h=clean((F+self.delta.multiply_elementwise(a))/w)
    return a,h
 def tr(self,A):return factor(6*A[0,1]+3*A[2,2]/self.r)
 def basis(self,t):
    for i in range(3):
        u=[0]*3; u[i]=1
        a,h=self.data(t,{t:self.Bmat(*u)})
        yield i,a,h,proj(a),self.tr(a)
 def pure(self,t,x,y,z):
    self.f[t]=[x,y,z]
    self.b[t]=self.Bmat(x,y,z)
    self.Q[t],self.H[t]=self.data(t,self.b)
    return self.Q[t],self.H[t]
if __name__=='__main__':
 d,t=symbols('d t',positive=True)
 S=Star(d)
 k=d+1
 M0=-2*k**2*(t-1)*(t+1)/(t*(t-3*k)*(t-k)*(t+k))
 Mp=-2*k**2*(t-d)*(t-d-2)/(t*(t-2*k)*(t-k)*(t+2*k))
 Mm=k**2*(8*t**2-8*k*t-d*(d+2))/(2*t*(t-2*k)*(t-k)*(t+k))
 targets=[[M0,0,0],[0,0,Mp],[0,Mm,0]]
 for i,a,h,p,v in S.basis(t):
    assert all(factor(x-y)==0 for x,y in zip(p,targets[i]))
    print(i,'constraints',p,'trace',v)
 a,h=S.pure(d,0,1,0)
 assert factor(S.tr(a)+6*k**2/(3*d+2))==0
 assert factor(h[0,1]+3*d*(d+2)/8)==0
 print('first step',a,h,proj(a),S.tr(a))
 r,h=S.data(2*d,S.b)
 print('residual',r,proj(r))
 g=next(x for x in S.basis(2*d) if x[0]==2)
 z=factor(-proj(r)[1]/g[3][1])
 assert factor(z-(15*d*d+2*d-16)/(4*(5*d-6)))==0
 print('z correction',z,'U correction',factor(z-Q(1,3)))

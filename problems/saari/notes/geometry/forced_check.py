"""Exact checks with a small prime for the equal-mass two-frequency case."""
from exp import run,Q,I,r,a,E
from math import isqrt
from functools import reduce
def check_A(D):
  assert not D[2,'reg'].d
  X=I*a**2
  A=Q(514,3)+Q(3829,30)*r+Q(640,3)*r**2
  B=-Q(46411,45)+Q(2604,5)*r-2048*r**2
  t3=(1-I)*(A+Q(112,45)*E-Q(7,6)*X+Q(31,120)*r**2/X)
  t4=B-64*E+(42+Q(19,2)*r**2)*X+(Q(57,20)*r-Q(23,10)*r**2)/X
  assert not (D[3,'trace']-t3).d and not (D[4,'trace']-t4).d
  # A rigorous size check using 1.259<r<1.260.
  lo,hi=Q(1259,1000),Q(1260,1000)
  assert lo**3<2<hi**3
  assert Q(514,3)+Q(3829,30)*lo+Q(640,3)*lo**2>670
  assert -Q(46411,45)+Q(2604,5)*hi-2048*lo**2<-3620
  assert 42+Q(19,2)*hi**2<58
  assert 0<Q(23,10)*lo**2-Q(57,20)*hi<Q(23,10)*hi**2-Q(57,20)*lo<Q(1,10)
  # If E>=0, the first equation needs X>0 with X>570
  # or X<0 with |X|^{-1}>1500. Eliminate E exactly.
  # The resulting coefficients of X, 1 and 1/X are all positive.
  assert Q(112,45)*42 >64*Q(7,6)
  assert 64*670>Q(112,45)*3700
  assert 64*Q(31,120)*lo**2>Q(112,45)*Q(1,10)
  # For X<0, -B+64E exceeds 3620+64E,
  # while (23r^2/10-57r/20)/(-X) is bounded by T3.
  assert Q(31,120)*lo**2>Q(2,5)
  assert Q(514,3)+Q(3829,30)*hi+Q(640,3)*hi**2<680
  print('A passed')
def check_B(D):
  assert not (D[2,'reg']-(12*I*a-2*I*r/a)).d
  im=Q(98,15)/a+36*a+Q(146,45)*r/a+Q(122,15)*r**2*a
  diff=D[3,'trace']-I*im
  assert all(t[0]==t[-1]==t[-2]==0 for t in diff.d)
  print('B passed')
def trim(p):
  p=[int(x)%prime for x in p]
  while p and not p[-1]: p.pop()
  return p
def add(a,b):
  return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])
def scale(n,a):return trim([n*x for x in a])
def sub(a,b):return add(a,scale(-1,b))
def mul(a,b):
  if not a or not b:return []
  c=[0]*(len(a)+len(b)-1)
  for i,v in enumerate(a):
    for j,w in enumerate(b): c[i+j]+=v*w
  return trim(c)
def mp(*args):return reduce(mul,args,[1])
def pw(a,n):return mp(*([a]*n))
def rem(a,b):
  while len(a)>=len(b):a=sub(a,[0]*(len(a)-len(b))+scale(a[-1]*pow(b[-1],-1,prime),b))
  return a
def gcd(a,b):
  while b:a,b=b,rem(a,b)
  return scale(pow(a[-1],-1,prime),a)
def check_C(D,pr,iv,rv,av):
  global prime
  prime=pr
  assert all(prime%j for j in range(2,isqrt(prime)+1))
  assert (iv**2+1)%prime==(rv**3-2)%prime==(6*av**2+iv*rv)%prime==0
  assert not (D[2,'reg']-(-12*a-2*r/a+12*I*a-2*I*r/a)).d
  def terms(n):
    d={}
    for (i,j,ax,z,hx,kx),q in D[n,'trace'].d.items():
      assert (hx-kx)%2==0
      assert z+2*(hx//2+hx%2)+kx//2<=n//2-1
      if n==4: assert hx==0
      if n==10: assert hx//2+hx%2<=2
      v=(pow(iv,i,pr)*pow(rv,j,pr)*pow(av,ax,pr)*q.numerator*pow(q.denominator,-1,pr))%pr
      key=(hx//2,hx%2,kx//2)
      d[key]=add(d.get(key,[]),[0]*z+[v])
    return d
  f=terms(4)
  assert all(e1==e2==0 and len(c)<=2-e3 for (e1,e2,e3),c in f.items())
  K=scale(-pow(f[0,0,1][0],-1,pr),f[0,0,0])
  def rep(n):
    R={}
    for (h,j,k),c in terms(n).items():
      assert len(c)-1+2*h+2*j+k<=n//2-1 if n<10 else True
      R[h,j]=add(R.get((h,j),[]),mul(c,pw(K,k)))
    return R
  L=rep(6);M=rep(8);N=rep(10)
  assert set(L)|set(M)=={(0,0),(1,0),(0,1)}
  det=sub(mul(L[1,0],M[0,1]),mul(L[0,1],M[1,0]))
  H=sub(mul(L[0,1],M[0,0]),mul(L[0,0],M[0,1]))
  F=sub(mul(L[0,0],M[1,0]),mul(L[1,0],M[0,0]))
  P=sub(mp(det,H,K),mul(F,F))
  Q=[]
  for (h,j),c in N.items():
    assert h+j<=2
    # Degree bounds also checked on exact supports, before reduction.
    Q=add(Q,mp(c,pw(H,h),pw(F,j),pw(det,2-h-j)))
  for (i,j,ax,z,hx,kx),q in D[10,'trace'].d.items():
    n=hx//2+hx%2
    assert n<=2 and z+kx//2+2*n<=4
  print('prime',pr,'images',iv,rv,av,'K',K,'det',det,'P',P,'Q',Q,'gcd',gcd(P,Q),flush=True)
  assert P==[4,97,10,25,51,19,33]
  assert Q==[20,19,7,80,35,15,6]
  assert len(P)==len(Q)==7 and gcd(P,Q)==[1]
if __name__=='__main__':
  check_A(run((1,1),4))
  check_B(run((1,-1),4))
  check_C(run((-1,-1),10),101,10,26,23)

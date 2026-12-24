"""Small physical and negative controls for the single-axis moment formulas.
The checks include a complex rank-three projector and a mock matrix
at the boundary where the odd-sign argument is needed.
"""
from fractions import Fraction as Q
from itertools import product, permutations
from pathlib import Path
import sys
if not __debug__:raise ValueError("Run without -O")
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'checks'))
import axes
ns=vars(axes)

# Scalar comparisons in geometry.tex, odd.tex. All fractions are exact.
for r,H,s,k,f,U in [('0.903','0.55','0.10','1306909/602000','1.423231077','1.42'),
                    ('0.870','0.60','0.075','48951/23200','1.28912175','1.28')]:
    r,H,s,k,f,U=map(Q,(r,H,s,k,f,U))
    assert 2*r*r>Q('1.411') and Q(10,9)-r*r<H*H and H+2*s==Q(3,4)
    assert r**3+Q(3,4)*r*r+(2*H*s+s*s)*r-6*H*s*s==f>U
    assert (3*r*r+Q(3,2)*r+2*H*s+s*s)/(2*r)==k
    assert 2*r+Q(3,4)>k and 0<2*k<Q('4.4')
    print('cubic margin',f-U)
r=Q('.9')
c=Q(35,36)
e=Q(7,6)*Q('.76')
k=Q(3,2)*c*r+e
assert c*r**3+e*r*r==Q('1.42695') and k==Q(2639,1200)
assert r*r-2*Q('.135405')>Q('.73')**2
assert Q(10,9)-r*r<Q('.55')**2
assert Q(10,9)-Q(7,6)*r*r<Q('.167')<Q('.1')*2*r
assert Q('.903')+Q('.55')<Q('1.5') and (k-Q('.05'))*Q(4,3)>Q('2.7')
assert Q('4.7')-2*k + Q('2.7')*Q('.73')-2 > Q('.27')
assert Q('.27')*Q('.004')>Q('.001') and r*r-2*Q('.004') > Q('.895')**2
for t in map(Q,('.004','.167')):
    y=Q('.31')*t-Q('.001')
    assert y>0 and y*y>Q(8,15)*t**3
ms=(6+7*Q('.55'))/(Q('.895')+Q('.55'))
bound=49*Q('.895')**2/36*(1/ms-Q(1,7))
assert ms==Q(1970,289) and bound>Q('.004')
print('variance floor',bound,'final mixed slack',Q('1.42695')+Q('.001')-Q('1.4279'))

# Rank-three projector on two qubits with complex entries, scaled by 20.
# All complex arithmetic uses Gaussian integers of magnitude well below 2**53.
# This projector checks the universal three-copy algebra. It need not be a code.
A=(((1,0),(0,1)),((0,1),(1,0)),((0,-1j),(1j,0)),((1,0),(0,-1)))
v=[1,2j,3+1j,1-2j]
I=range(4)
R=[[20*(i==j)-v[i]*v[j].conjugate() for j in I] for i in I]
assert all(sum(R[i][k]*R[k][j] for k in I)==20*R[i][j] for i,j in product(I,repeat=2))
def img(k,l,flip,swap,spin):
    def pos(i):
        return (((i&1)<<1)|(i>>1) if swap else i)^flip
    def elem(i,j):
        x,y=pos(i),pos(j)
        coef=1j**(k*((i>>1)-(j>>1))+l*((i&1)-(j&1)))
        if spin: return coef*(-1)**((x^y).bit_count())*R[y^3][x^3]
        return coef*R[x][y]
    return [[elem(i,j) for j in I] for i in I]
states=[img(*g) for g in product(I,I,I,range(2),range(2))]
def tr3(p,q,t):
    return sum(A[p][i][j]*A[q][j][k]*A[t][k][i] for i,j,k in product(range(2),repeat=3))/2
phi={(p,q):tr3(p,q,p^q) for p,q in product(I,repeat=2)}
# Check the Fourier phase identity on all one-site labels, including odd ones.
bad=0
for x,y,p in product(I,repeat=3):
    q=p^x^y
    tr4=sum(A[p][i][j]*A[x][j][k]*A[q][k][l]*A[y][l][i] for i,j,k,l in product(range(2),repeat=4))/2
    assert phi[x,y]*tr4==phi[p,x]**2*phi[p,q]
    bad+=bool(phi[x,y]*tr4!=phi[p,q])
print('Fourier phases 64/64, dropping the commutation sign would fail',bad)
a=list(product(I,repeat=2))
rs={p:[sum(S[i][j]*A[p[0]][j>>1][i>>1]*A[p[1]][j&1][i&1] for i,j in product(I,repeat=2)) for S in states] for p in a}
# Compare the actual twirled sums to the checker orbit identification.
M={}
for x,y in product(a,repeat=2):
    t=tuple(i^j for i,j in zip(x,y))
    val=phi[x[0],y[0]]*phi[x[1],y[1]]*sum(i*j*k for i,j,k in zip(rs[x],rs[y],rs[t]))
    w=tuple(ns['marks'][ns['pattern'](i,j)] for i,j in zip(x,y))
    key=ns['key'](w)
    if key is None:assert val==0
    assert val==M.setdefault(key,val) and val.imag==0
print('all 256 two-site label pairs agree under twirl',len(M),'orbits including zero class')
# Use actual bit permutation and physical partial transpose, independently of
# Pauli expansions. Q_ab corresponds to tensor products of selected positions.
pos=[(0,0)]+list(product((1,2,4),repeat=2))
def combine(u,v):
    return tuple(2*((u>>j)&1)+((v>>j)&1) for j in (2,1,0))
def raw(x,y,g,spin):
    h=1
    if spin:
        h=(-1)**(x[0]^y[0]).bit_count()
        x,y=(3-y[0],*x[1:]),(3-x[0],*y[1:])
    s=[y[i] for i in g]
    return h*64*sum(S[x[0]][s[0]]*S[x[1]][s[1]]*S[x[2]][s[2]] for S in states)
count=err=0
for g in permutations(range(3)):
    for spin in (False,True):
        L=ns['local'](g,spin)
        for i,j in product(range(10),repeat=2):
            x,y=(combine(pos[i][k],pos[j][k]) for k in (0,1))
            u=sum(b*d*M[ns['key'](ns['word'](a+c))] for a,b in L[i].items() for c,d in L[j].items())
            z=raw(x,y,g,spin)
            assert u==z,(g,spin,x,y,u,z)
            count+=1
            if spin and z and (x[0]^y[0]).bit_count()%2:err+=1
print('direct three-copy entries',count,'spin sign omission detected on',err)
assert err>0
# Logical transposition of the two swaps and cycles, acting on 3^3 dimensions.
L=list(product(range(3),repeat=3))
def transperm(g):
    return [[int((y[0],x[1],x[2])==tuple((x[0],y[1],y[2])[i] for i in g)) for y in L] for x in L]
def mm(P,Q):
    return [[sum(x*y for x,y in zip(u,v)) for v in zip(*Q)] for u in P]
A,D,F,G=map(transperm,((1,0,2),(2,1,0),(1,2,0),(2,0,1)))
assert [mm(A,D),mm(D,A)] in ([F,G],[G,F])
def third(keep):
    return [[8*(i==j)-3*(A[i][j]+D[i][j])+keep*(F[i][j]+G[i][j]) for j in range(27)] for i in range(27)]
T=third(1)
assert mm(T,T)==[[8*x for x in row] for row in T] and T==list(map(list,zip(*T)))
assert sum(T[i][i] for i in range(27))==8*21
w=[int(x==y and z==0) for x,y,z in L]
B=third(0)
neg=sum(w[i]*B[i][j]*w[j] for i,j in product(range(27),repeat=2))
assert neg<0
print('logical test rank 21, quadratic value without cycles',neg)

# Two endpoint controls outside the KL hypotheses.
# A physical product-state mixture with identical site means r Z and
# nonzero distinct-site pairs only in XX. Average over a uniform global
# X sign and site Z signs t with probabilities below.
r=Q('.11')
b=Q('.88')
h=b-r*r/b
xx=h/6
assert xx+b*b<=1
ts=list(product((-1,1),repeat=7))
pr=[(1+sum(t)*r/b)/128 for t in ts]
assert sum(pr)==1 and min(pr)>0
assert sum(y*t[0]*b for y,t in zip(pr,ts))==r
assert sum(y*t[0]*t[1]*b*b for y,t in zip(pr,ts))==0
# On uniform X and -iY, C acts by [[h,r],[r,0]].
assert h+r*r/b==b and b>h
assert b*b<=h*h+14*r*r and Q(7,6)*h*h+28*r*r<Q('1.411')
assert b*b>7*r*r
print('complex correction control',b,h,b-h)
# B from a mock moment tuple, zero single means, constant off-diagonal -0.15.
h=Q('.9')
z=Q(7,12)*h*h
W=-Q(35,36)*h**3
assert 2*z<Q('1.411') and z<Q(5,9)
assert Q('1.5')*z-W<Q('1.42') and Q('1.5')*z+W<Q('1.28')
assert Q('1.52')*z-W<Q('1.4279') and 7-7*h<1
print('mock mixed score and odd-square value',Q('1.52')*z-W,7-7*h)

# Count all ordered one-step products in E_1(D) by a Pauli mask on 14 bits.
from collections import Counter
singles=[u << (2*i) for i in range(7) for u in (1,2,3)]
step=Counter(i^j for i in singles for j in [0]+singles)
assert len(step)==211 and step[0]==21 and sum(step.values())==462
assert all(n==(3 if k in singles else 2) for k,n in step.items() if k)
# Two operator bounds for B, one by K, one by the identity.
relative=max(10*step[k]+int(k!=0 and k not in singles) for k in step)
absolute=21+Q(21,2)*Q('1.87')
denominator=10+40000*(relative+10*absolute)
assert relative==210 and absolute<41 and denominator<25000000
assert 10+40000*(relative+410)==24800010
assert 10+40000*(relative+420)>25000000
print('Ordered products',sum(step.values()),'relative',relative,
      'absolute',absolute,'spectral denominator before rounding',denominator)

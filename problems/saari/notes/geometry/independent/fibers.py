import json
from pathlib import Path
from math import lcm,comb,prod
from fractions import Fraction as R
f=json.loads(Path('polys.json').read_text())
bases=([0,1],[-1,1],[-1,4],[-3,4],[1,-3,3],[-18,91,-139,67])
def check(b,k,c,bad,which):
    # Clear all rational denominators before ruling out a monic or nonmonic fiber.
    # Use pseudo-remainders for integer polynomial reduction.
    q=lcm(*(den for _,den in c))
    p=[num*(q//den) for num,den in c] or [0]
    def product(x,y):
        a=[0]*(len(x)+len(y)-1)
        for i,u in enumerate(x):
            for j,v in enumerate(y):a[i+j]+=u*v
        return a
    pp=[[1]]
    for _ in range(max(len(a)-1 for a in which+[bad])):pp.append(product(pp[-1],p))
    def zero(a,t):
        n=len(a)-1
        z=[0]*(max(len(r) for r in a)+len(pp[n]))
        for i in range(t,n+1):
            w=comb(i,t)*q**(n-i)
            for j,y in enumerate(product(a[i],pp[i-t])):z[j]+=w*y
        for j in range(len(z)-1,len(b)-2,-1):
            w=z[j]
            if w:
                z=[a*b[-1] for a in z]
                for i,h in enumerate(b): z[j+1-len(b)+i]-=w*h
            assert z.pop()==0
        return not any(z)
    assert zero(bad,0)
    for a in which:
        assert all(zero(a,t) for t in range(k))
for m,b,k,c,bad in f['bases']:
    check(b,k,c,bad,[f['G'],f['L']])
    print('integer pseudo-remainders',len(b)-1,m,k,'PASS')
# The two simple exceptional values can be tested by substituting directly in E.
E=f['E']
assert len(E)==3 and E[0][0]==0 and E[1][0]*8==E[2][0]!=0
assert sum(E[0])==sum(E[1])==0 and sum(E[2])
for j,(b,c,bad) in enumerate(zip(bases[2:],([],[(1,4)],[(0,1),(1,3)],[(3,2),(-35,6),(31,6)]),([[0],[1]],f['H'],f['Disc'],f['N']))):
    check(b,1,c,bad,[E])
    hits=[]
    for i,a in enumerate(f['small']):
        try: check(b,1,c,bad,[a])
        except AssertionError:continue
        else:hits.append(i+1)
    print('small fiber',b,'occurs in',hits)
# Direct sign check at a positive-mass real inner shape.
l=[11,10,-10]
def rot(i):return (i,(i+1)%3,(i+2)%3)
C=list(map(rot,range(3)))
x=[i**3 for i in l];d=[x[j]-x[k] for i,j,k in C]
h=[l[i]**2*(2*x[i]-x[j]-x[k])-(l[j]**2-l[k]**2)*(x[j]-x[k]) for i,j,k in C]
m=[R(y,z) for y,z in zip(h,x)];M=sum(m);assert min(m)>0
q=[R(y,z) for y,z in zip(d,m)]
assert sum(a*b for a,b in zip(m,q))==sum(a*b*c for a,b,c in zip(m,q,x))==0
B=[q[j]-q[k] for i,j,k in C]
assert all(q[i]==(m[j]*B[k]-m[k]*B[j])/M for i,j,k in C)
assert all(q[i]!=(m[k]*B[j]-m[j]*B[k])/M for i,j,k in C)
print('exact centered vector',x,d,h,m,M,q,B)

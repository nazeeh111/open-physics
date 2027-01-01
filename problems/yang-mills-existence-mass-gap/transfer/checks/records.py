"""Two opposite strips and a thermal spectrum. Python 3.11+, standard library.

Integer or rational arithmetic for the assertions. The S3 transfer comes
from one spatial vertex with three loops and a nontrivial commutator
weight. It checks Wilson transfer identities, not any continuum inputs.
"""
from fractions import Fraction as Q
from itertools import product, permutations
from math import prod, isqrt


def check(ok,label):
    if not ok:
        raise ArithmeticError(label)


def tr(A):
    return sum(A[i][i] for i in range(len(A)))


def transpose(A):
    return list(zip(*A))


def mul(A,B):
    t=transpose(B)
    return [[sum(x*y for x,y in zip(a,b)) for b in t] for a in A]


def power(A,n):
    if not n:
        return [[int(i==j) for j in range(len(A))] for i in range(len(A))]
    if n==1:
        return A
    b=power(A,n//2)
    z=mul(b,b)
    return mul(z,A) if n%2 else z


def gram(A):
    return mul(A,transpose(A))


def det3(A):
    (a,b,c),(d,e,f),(g,h,i)=A
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def root_bounds(z,t=10**32):
    n=isqrt(z.numerator*t*t//z.denominator)
    a,b=Q(n,t),Q(n+1,t)
    check(a*a<=z<b*b,'root enclosure')
    return a,b


def purity(Qxy):
    # Trace of the square of the Gram matrix of the entrywise root.
    l,h=( [[root_bounds(x)[i] for x in row] for row in Qxy] for i in (0,1))
    return tuple(tr(power(gram(A),2)) for A in (l,h))


def wilson():
    G=range(6)
    per=list(permutations(range(3)))
    M=[[per.index(tuple(a[b[i]] for i in range(3))) for b in per] for a in per]
    inv=[r.index(0) for r in M]
    def mult(*x):
        y=0
        for z in x:
            y=M[y][z]
        return y
    def adj(g,h):
        return mult(g,h,inv[g])
    def conj(g,x):
        return tuple(adj(g,a) for a in x)
    def kind(a):
        return 0 if not a else 1 if a==inv[a] else 2
    # In the two-dimensional irreducible representation at beta=log 4
    # these are 2 exp(beta Re Tr(g)/2) in the three conjugacy classes.
    def w(a):
        return (8,2,1)[kind(a)]
    def magnetic(x):
        return prod(w(mult(x[i],x[j],inv[x[i]],inv[x[j]]))
                    for i,j in ((0,1),(0,2),(1,2)))
    def temporal(x,y):
        return sum(prod(w(mult(inv[a],adj(g,b))) for a,b in zip(x,y)) for g in G)
    states=list(product(G,repeat=3))
    orbits=sorted({min(conj(g,x) for g in G) for x in states})
    n=len(orbits)
    size=[len({conj(g,x) for g in G}) for x in orbits]
    check(sum(size)==216 and n==49,'conjugacy classes')
    K=[[temporal(x,y) for y in orbits] for x in orbits]
    check(all(list(u)==v for u,v in zip(transpose(K),K)),'symmetric kernel')
    R=[k*magnetic(x) for x,k in zip(orbits,size)]
    T=[[v*r for v,r in zip(row,R)] for row in K]
    # The orbit transfer T is similar to sqrt(R) K sqrt(R).
    # Check the original one-step sum on all 216 configurations.
    check(tr(T)==sum(magnetic(x)*temporal(x,x) for x in states),'one step')
    check(min(R)>0 and min(map(magnetic,orbits))<max(map(magnetic,orbits)),
          'nonconstant spatial action')
    A=power(T,2)
    Z=tr(power(A,2))
    check(all(A[i][j]*R[i]==A[j][i]*R[j] for i,j in product(range(n),repeat=2)),
          'detailed balance at distance 2')
    P=[[Q(A[i][j]*A[j][i],Z) for j in range(n)] for i in range(n)]
    check(sum(map(sum,P))==1,'opposite pairs')
    c2=Q(tr(power(A,4)),Z**2)
    c3=Q(tr(power(A,6)),Z**3)
    d3=1-3*c2+2*c3
    check(0<d3<1,'three labels')
    low,high=purity(P)
    check(low<=c2<=high and high-low<Q(1,10**27),'entrywise root purity')
    # Group by the class of just the first spatial loop.
    J=[[Q(0) for _ in range(3)] for _ in range(3)]
    for i,j in product(range(n),repeat=2):
        J[kind(orbits[i][0])][kind(orbits[j][0])]+=P[i][j]
    l,h=purity(J)
    check(c2<l<h<1,'erasing two of the loops')
    # Test the swap expectation on the coarser, strictly positive table.
    u,v=Q(0),Q(0)
    for a,b,c,d in product(range(3),repeat=4):
        p=J[a][b]*J[c][d]
        alt=J[a][d]*J[c][b]
        lo,hi=root_bounds(alt/p)
        u+=p*lo
        v+=p*hi
    check(max(l,u)<=min(h,v),'swaps from probabilities')
    print('S3 Wilson on 4 x 1 x 1 x 1, 216 slices and',n,'orbit states')
    print('Thermal purity, probability of three different labels (rounded)',
          format(float(c2),'.11g'),format(float(d3),'.11g'))
    print('Purity after retaining only one conjugacy class (rounded)',
          format(float(l),'.11g'))


def thick():
    T=[[4,1],[1,4]]
    m=3
    Z=tr(power(T,6))
    slabs=list(product(range(2),repeat=3))
    def pair(a,b):
        cyc=a+b
        return prod(T[i][j] for i,j in zip(cyc,cyc[1:]+cyc[:1]))
    P=[[pair(a,b) for b in slabs] for a in slabs]
    check(sum(map(sum,P))==Z,'thick observation mass')
    F=[[isqrt(x) for x in row] for row in P]
    check([[x*x for x in row] for row in F]==P,'perfect squares')
    q2=Q(tr(power(gram(F),2)),Z**2)
    p2=Q(tr(power(T,12)),Z**2)
    check(q2<p2,'thickness changes the purity despite exact center recovery')
    diff=Q(0)
    C=power(T,m)
    for i,a in enumerate(slabs):
        for j,b in enumerate(slabs):
            # Probability conditioned on centers, independently filling both strips.
            scale=isqrt(T[a[0]][a[1]]*T[a[1]][a[2]]*T[b[0]][b[1]]*T[b[1]][b[2]])
            diff+=Q((F[i][j]*25-C[a[1]][b[1]]*scale)**2,625*Z)
    check(diff==Q(80,481) and 0<diff<=2*(1-Q(Z,625*tr(power(T,2)))),'affinity bound')
    print('Two-state center and thick purities',p2,q2,'squared error',diff)


def determinant():
    U=[[5,1,2],[3,4,1],[1,1,6]]
    S=sum(x*x for row in U for x in row)
    G=gram(U)
    target=1-3*Q(tr(power(G,2)),S**2)+2*Q(tr(power(G,3)),S**3)
    check(target==Q(6*det3(U)**2,S**3)>0,'third exterior power')
    v=Q(0)
    for a in product(range(3),repeat=3):
        for b in product(range(3),repeat=3):
            A=[[U[i][j] for j in b] for i in a]
            diag=prod(A[i][i] for i in range(3))
            v+=Q(diag*det3(A),S**3)
    check(v==target,'signed permutation estimate')
    print('Three-copy determinant, 729 ordered pairs of triples',v)


def heat():
    # Relation between a short insertion and its reflected repeats.
    # Work with integers until the scalar final checks.
    T=[[3,1,1],[1,4,2],[1,2,3]]
    count=0
    for t in range(8,21,2):
        for p in range(t,4*t+1,2):
            k=(p+t-1)//t
            d=p//(2*k)
            h=p//2-k*d
            if t-d-h<1:
                continue
            # Condition on two adjacent slice labels inside the slab.
            for a,b in product(range(3),repeat=2):
                A=[[T[i][j] if (i,j)==(a,b) else 0 for j in range(3)] for i in range(3)]
                A=mul(A,power(T,d-1))
                R=power(T,2*h)
                X=tr(mul(power(gram(A),k),R))
                Y=tr(power(gram(mul(power(T,h),A)),k))
                z=tr(mul(A,power(T,p-d)))
                short=tr(mul(A,power(T,t-d)))
                small=tr(power(T,t-d-h))
                # T^h / 8^h is a contraction by the row sum bound.
                check(Y<=X*8**(2*h*(k-1)),'compression')
                check(X<=z,'positive path bound')
                check(short**(2*k)<=Y*small**(2*k),'trace product')
                count+=1
    print('Reflected events and leftover powers checked',count)


def missed():
    for n in (2,10,100,10000):
        # A hidden symmetric two-state chain with eigenvalues 1, 1-1/n.
        r=Q(n-1,n)
        q=r**4/(1+r**4)
        check(q>0 and q<Q(1,2),'hidden weight')
        p=Q(1,2)+r**2/(1+r**4)
        check(2*p-1==2*r**2/(1+r**4),'opposite correlation')
    check(q>Q(49,100),'hidden weight approaches half')
    print('Independent omitted chain, missing Gibbs weight at n=10000 exceeds 0.49')


def frame():
    # The 12 directions on the cube edges form an isotropic law on S^2.
    U=[x for x in product((-1,0,1),repeat=3) if sum(t*t for t in x)==2]
    check(len(U)==12,'directions')
    n=len(U)
    # u=x/sqrt(2), z=sqrt(3/n)*u. Check the linear map
    # L(C)=3 E[(u^t C u) u u^t] on a symmetric basis.
    def dot(x,y):
        return sum(a*b for a,b in zip(x,y))
    def fourth(C):
        c=[dot(x,[dot(y,x) for y in C]) for x in U]
        return [[Q(3*sum(t*x[i]*x[j] for x,t in zip(U,c)),4*n)
                 for j in range(3)] for i in range(3)]
    def check_mode(C,lam):
        check(fourth(C)==[[lam*x for x in row] for row in C],'isotropic fourth moments')
    check_mode([[int(i==j) for j in range(3)] for i in range(3)],1)
    for i in (1,2):
        check_mode([[int(a==b==0)-int(a==b==i) for b in range(3)]
                   for a in range(3)],Q(1,4))
    for i,j in ((0,1),(0,2),(1,2)):
        check_mode([[int((a,b)==(i,j) or (a,b)==(j,i)) for b in range(3)]
                   for a in range(3)],Q(1,2))
    # Four orthonormal functions on these 12 points. The root of the
    # joint density has eigenvalues proportional to (8,2,1,1).
    # A row contains the constant and the three vector coordinates.
    vals=[8,2,1,1]
    norm=sum(v*v for v in vals)
    F=[[Q(8,n)+Q(dot(tuple(z*s for z,s in zip(x,vals[1:])),y),8)
          for y in U] for x in U]
    check(min(map(min,F))>0 and tr(gram(F))==norm,'root law')
    for j,v in enumerate(vals):
        f=[1 if not j else x[j-1] for x in U]
        check([dot(row,f) for row in F]==[v*x for x in f],'eigenmodes')
    B=[[v*v/norm for v in row] for row in F]
    marg=list(map(sum,B))
    tests=[[x[i] for x in U] for i in range(3)]
    C=[[dot(f,[dot(row,g) for row in B])-dot(f,marg)*dot(g,marg)
        for g in tests] for f in tests]
    check(all(C[i][j]==0 for i,j in product(range(3),repeat=2) if i!=j),'diagonal tests')
    check(min(C[i][i] for i in range(3))>=Q(1,49*norm),'three binary tests')
    print('Frame eigenvalues 1, 1/2 three times, 1/4 twice. Sign covariances',
          *(str(C[i][i]) for i in range(3)))
    # A product of weakly correlated signs. The exact supremum over
    # bounded centered-covariance tests follows from diagonalizing in
    # the products of signs. Interval arithmetic encloses the top weight.
    for m in (2,4,8,16,32,64):
        n=m*m
        lo,hi=root_bounds(Q(n-1,n),10**10)
        check(Q(3,4)<((1+lo)/2)**n<=((1+hi)/2)**n<Q(4,5),'diffuse weights')
    print('4096 weakly correlated signs, covariance optimum 1/64, top weight below 4/5')



def indefinite():
    x=[-Q(4,5),Q(0),Q(4,5)]
    J=[[(1+i*j)/9 for j in x] for i in x]
    check(min(map(min,J))>0 and list(map(sum,J))==[Q(1,3)]*3,'uniform marginals')
    C=[[v-Q(1,9) for v in row] for row in J]
    check(C[0][0]>0,'nonzero covariance')
    for i,j,k,l in product(range(3),repeat=4):
        check(C[i][k]*C[j][l]==C[i][l]*C[j][k],'rank one covariance')
    a0,a1=root_bounds(9*J[0][0])
    b=Q(3,5)
    check(b*b==9*J[0][2] and b<a0 and a1+b<2,'indefinite amplitude')
    print('Positive table with covariance rank one and negative root determinant')


if __name__=='__main__':
    wilson()
    thick()
    determinant()
    heat()
    missed()
    frame()
    indefinite()

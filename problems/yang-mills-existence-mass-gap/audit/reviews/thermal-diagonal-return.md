# Diagonal thermal transfer

I verified Stack+ packet 53b83e645d3abd36e479130c8031df55ef9c7669271bfd19051c7eea161b3e37 in work/dynamics-resume at SHA e7c7bc4c1923522409f277a672b3d9a63c5b1bf324ced96b4a70ec745878928b. §§1–2, including Theorem 1.1 and the scope of the inputs, pass. I did not audit the coordinate continuation proof in §§3–6.

For the normalized complex-matrix embedding the Gaussian integral in (2.1) is the exponential of $\beta(1+\iota(g)\cdot\iota(h))-2\beta$. The two lower and upper paths must run between opposite vertices in the same order. In a square with bottom, right, top, left positive links $a,b,c,d$ the resulting transports are $d^{-1}a$ and $cb^{-1}$, giving the Wilson plaquette by cyclic invariance. The layer reflection swaps those transports exactly after reversing the advancing links. The Gaussian variable is preserved. The half $yz$ weights pair correctly, every mixed plaquette belongs to one strip, and compactness and Gaussian exponential moments suffice for the Hilbert–Schmidt kernels. Thus the alternating product gives positive two-strip powers in either starting parity. This needs no untwisted reflection positivity of the original torus.

The two period generators in $(n,m')$ follow by adding and subtracting the original coordinate generators. Passing from $n=L$ back to zero subtracts $L$ in $m'$, an involution mod $2L$ that also preserves layer parity. The original trace therefore has the twist. On the auxiliary $2w$-layer untwisted cylinder, $(w,w),(L,-L)$ and $(w,w),(2L,0)$ span the same integer sublattice because $Qw=L$. This gives the shorter ordinary-time period with shifted seam and unchanged bare coupling. Unitarity, sequence norm monotonicity and $\|T\|^L\le Z$ prove the stated power bounds without any positivity assertion on the twist.

For the marked square norm, translating after reflection puts both points on the axial slab, also for an odd starting diagonal layer. The positive margin $w/4-b$ suffices at fixed grids once the fine cutoff increases. The $2Q$th Schatten norm contributes the $1/(2Q)$ power of the time trace. The $Q$ repetitions close at period $Qw=L$ and contain $4Q$ points. The second cut doubles them and the exponent becomes $1/(4Q)$. The two unnormalized partition-function exponents are $1/Q$ each, precisely covering the normalization. All four initial axial margins are positive, all labels are admissible after conjugations and coordinate reversals, and after translation every center lands on the asserted common grid. In particular the interpolation uses only separated moments in the original cube. The point-free heat input is needed at fixed positive times in the original spatial volume.

Choosing a moving interval of real gaps at least $\delta$ and $aw=P/Q<\delta/8$ gives enough room for every fixed-width marked slab. The stationary starting point fixes the closing lift. Varying the moving point by $(h,h)$ changes the two adjacent layer lengths by $\pm2h/a$ with their parities unchanged on the mesh. The corresponding exponents of the two-layer operators change by $\pm h/a$. The residual odd strips have the claimed bounded norms. Holomorphy for positive real exponents follows by local finite-rank limits, and sufficient trace powers remain for a uniform bound on each substrip. Grid agreement gives uniqueness at fixed period. No estimate uniform in a growing period for diagonal motion follows.

The independent control below tests 4,096 noncommuting quaternion plaquette choices. Reversing the lower group-factor order fails in 384 cases. It checks 2,084 vertex identifications with both parities and 109,064 short-cover lattice vectors. This is a convention and counting control only.

```python
"""Noncommutative plaquette triangle orientation and diagonal quotient tests."""
from itertools import product
from fractions import Fraction as Q

def mul(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)

def inv(q):
    return (q[0],-q[1],-q[2],-q[3])

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

basis=[tuple(int(i==j)*s for i in range(4))
       for j,s in product(range(4),(-1,1))]
ngood=nbad=0
for a,b,c,d in product(basis,repeat=4):
    # Bottom x, right t, top x, left t respectively.
    curl=mul(mul(a,b),mul(inv(c),inv(d)))
    # Opposite vertices are (0,1), (1,0) in this order.
    lower=mul(inv(d),a)
    upper=mul(c,inv(b))
    assert dot(lower,upper)==curl[0]
    # Reflection (x,t)->(1-t,1-x) sends x advances to reversed t.
    aa,bb,cc,dd=inv(b),inv(a),inv(d),inv(c)
    assert mul(inv(dd),aa)==upper
    assert mul(cc,inv(bb))==lower
    ngood+=1
    nbad+=dot(mul(a,inv(d)),upper)!=curl[0]
assert nbad>0

def identify(x,t,L):
    n,m=x+t,x-t
    turns,k=divmod(n,L)
    return k,(m-turns*L)%(2*L)

ngrid=0
for L in (4,8,12,16):
    states={identify(x,t,L) for x,t in product(range(L),repeat=2)}
    assert states=={(k,m) for k in range(L) for m in range(2*L)
                    if (k-m)%2==0}
    for x,t in product(range(-L,L+1),repeat=2):
        assert identify(x+L,t,L)==identify(x,t,L)==identify(x,t+L,L)
        n,m=identify(x,t,L)
        # Centre of the xt plaquette has n+1,m, hence opposite parity.
        assert (n+1-m)%2==1
        sx=(m+1-(n+1==L)*L)%(2*L)
        st=(m-1-(n+1==L)*L)%(2*L)
        assert identify(x+1,t,L)==((n+1)%L,sx)
        assert identify(x,t+1,L)==((n+1)%L,st)
        for k in range(3):
            nx,mx=identify(x+k,t+k,L)
            assert nx==(n+2*k)%L
            assert (mx-m+(n+2*k)//L*L)%(2*L)==0
        ngrid+=1

ncovers=0
for q in (1,3,5,7):
    for w in (4,8):
        L=q*w
        # Compare quotient classes in the two presentations of a short cover.
        for x,t in product(range(-2*L,2*L+1),repeat=2):
            tilted=(x+t)%(2*w)==0 and (x-t)%(2*L)==0
            axial=t%w==0 and (x-t)%(2*L)==0
            assert tilted==axial
            ncovers+=1
        # Exact normalization after the time Holder and space CS cuts.
        assert Q(2,2*q)+Q(w,L)==Q(2*w,L)
        assert Q(1,2*q)/2==Q(1,4*q)
print("quaternion triangle and reversed-order failures",ngood,nbad)
print("diagonal grid points and cover vectors",ngrid,ncovers)

```

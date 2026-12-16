# A local realization of the sharp factor for heat decay

This is a separate contributing derivation, not an independent validation of its own mathematical ideas. Coherent Wilson derived this construction after reading the abstract trace example by momentum dynamics in Stack+ 6af2db6d835e8428231c90d9bf07fa0e1e47d406f77f864da3a2776324c62be7. The parent should retain credit outside manuscripts and obtain a separate fresh check of the construction. The following independent finite controls check normalization and the linear constraints.

Take D≥2 dimensions and the standard periodic product cubical structure, with all lengths at least two. Use cochains a∈C^{D−2}(F₂) and b=da. Under duality b consists of edge variables. Require Δ_i b_i=0 in every direction i, and give weight x per occupied dual edge, 0<x<1. The extra normalization is 2^{-binom(D−1,2)} per lattice site. The interaction has bounded range. The constraints force straight strings, which are automatically divergence-free over F₂. They are exact in primal cochains precisely when the parity of strings in each direction is even, because a dual cycle modulo square boundaries is classified by the D winding parities. One direct proof decomposes an even-degree subgraph into closed walks. Swapping consecutive steps on different axes changes the walk modulo a square boundary. Cancel reversed neighbors and translate the surviving cycles along parallel strips made of squares. The relation remains valid for period two, with two different positive bonds on that circle.

Rank d_{D−2} equals the rank of the dual square boundary. This is the cycle space dimension DV−V+1 less D, hence (D−1)(V−1). A preimage therefore has 2^{binom(D−1,2)V + D−1} possibilities. Independent line choices of even parity give one half of each bracket in rank-two-rate.md. The volume correction and the remaining factor 2^{D−1} give one half of the complete product. Omitting either total parity or the finite residual multiplicity changes the partition function. For D=2 the spins are ordinary bits and the condition is that every plaquette has even sum of its four bits. Every spin is a sum of a bit per row and one per column modulo two. The common simultaneous flip explains the factor of one half.

In transfer direction j, the j-oriented dual edge bits are spatial coboundaries b_j. The constraints across a time step are equality of these bits on the two time boundaries. This is a positive semidefinite kernel, also obtained from the indicator of a subgroup of the differences. Distribute x^{#b_j} by square roots at the two boundaries. The crossing bits have the form u+v+d_sp w, where u,v are the two spatial cochains, w the cochains on cells extending in time, and d_sp is the spatial coboundary. On the crossing cochain space the weight x^{#z} is positive definite by the nonnegative Walsh coefficients 1±x of each bit. The masks Δ_i z_i=0 for i≠j are subgroup indicators and preserve positivity by pointwise multiplication. Summing over w multiplies the Fourier coefficients by nonnegative constants times a subgroup annihilator. The matching kernel for b_j preserves positivity and so does the final diagonal sandwich. The normalization per step contributes only a positive scalar. Thus the ordinary transfer is positive semidefinite and local. Kernels can have null vectors. No claim about a strictly positive Wilson interaction is involved.

Python below verifies 15 shapes in dimensions two through six by exact elimination over F₂. On the four smallest images it computes 12 independent partition sums over the whole image of d, rejecting a wrong factor of two. Fifteen small crossing operators also pass integer Walsh positivity checks and reject a non-subgroup mask.


```python
"""Finite GF(2) controls for a straight-string realization of a heat example."""
from itertools import combinations,product
from math import comb,prod

def echelon(cols):
    red={}
    for v in cols:
        while v:
            j=v.bit_length()-1
            if j in red:
                v^=red[j]
            else:
                red[j]=v
                break
    return red

def coords(shape):
    return list(product(*(range(s) for s in shape)))

def plus(x,i,shape):
    return x[:i]+((x[i]+1)%shape[i],)+x[i+1:]

def edges(shape):
    d=len(shape)
    return {(x,i):1<<(d*j+i) for j,x in enumerate(coords(shape))
            for i in range(d)}

def squares(shape):
    e=edges(shape)
    for x in coords(shape):
        for i,j in combinations(range(len(shape)),2):
            yield e[x,i]^e[plus(x,i,shape),j]^e[x,j]^e[plus(x,j,shape),i]

def line_space(shape):
    e=edges(shape)
    for i,n in enumerate(shape):
        cols=[]
        for x in coords(shape):
            if x[i]: continue
            cols.append(sum(e[x[:i]+(a,)+x[i+1:],i] for a in range(n)))
        yield cols

def check_shape(shape):
    d=len(shape)
    v=prod(shape)
    b=list(squares(shape))
    basis=echelon(b)
    assert len(basis)==(d-1)*(v-1)
    assert len(b)-len(basis)==comb(d-1,2)*v+d-1
    full=[]
    even=[]
    for cols in line_space(shape):
        full.extend(cols)
        even.extend(x^cols[0] for x in cols[1:])
    assert len(echelon(full))==len(full)
    assert len(echelon(b+full))==len(basis)+d
    assert len(echelon(b+even))==len(basis)
    if len(basis)>15: return
    # Scan the actual square span without assuming any equality of line parity.
    span=[0]
    for col in basis.values():
        span+=[x^col for x in span]
    def straight(x):
        return all((not (x&line)) or (x&line)==line for line in full)
    for den in (2,3,5):
        # Multiply x=1/den by den^(dV) for integral output.
        actual=(1<<(d-1))*sum(den**(d*v-z.bit_count())
                                for z in span if straight(z))
        expect=prod((den**n+1)**(v//n)+(den**n-1)**(v//n)
                    for n in shape)
        assert expect==2*actual
        assert expect!=actual and expect!=actual*4

def fourier(vals):
    # Integer Walsh transform.
    vals=vals.copy()
    half=1
    while half<len(vals):
        for a in range(0,len(vals),2*half):
            for i in range(a,a+half):
                x,y=vals[i],vals[i+half]
                vals[i],vals[i+half]=x+y,x-y
        half*=2
    return vals

def check_cross(shape):
    # Spatial (D-2)-cells identify with dual spatial edges. Temporal cells
    # give the spatial dual square incidence B. Crossing cochains are
    # u+v+B t. The b_j matching kernel also requires div(u+v)=0.
    v=coords(shape)
    e=edges(shape)
    lines=sum(list(line_space(shape)),[])
    def straight(z):
        return all((not (z&line)) or (z&line)==line for line in lines)
    div=[sum(e[x,i]+e[x[:i]+((x[i]-1)%shape[i],)+x[i+1:],i]
                 for i in range(len(shape))) for x in v]
    span=[0]
    for col in echelon(squares(shape)).values():
        span+=[x^col for x in span]
    for deg in (2,3,5):
        f=[deg**(len(e)-x.bit_count()) if straight(x) else 0
            for x in range(1<<len(e))]
        assert min(fourier(f))>0
        h=[sum(f[x^b] for b in span) for x in range(len(f))]
        assert min(fourier(h))>=0
        for x in range(len(f)):
            if any((x&z).bit_count()%2 for z in div):
                assert h[x]==0
        # A non-subgroup single-occupancy mask has negative transform.
        assert min(fourier([int(x.bit_count()==1) for x in range(len(f))]))<0
count=small=0
for d in range(2,7):
    for shape in ((2,)*d,(3,)+(2,)*(d-1),(2,)*(d-1)+(4,)):
        check_shape(shape)
        count+=1
        small+=int((d-1)*(prod(shape)-1)<=15)
for shape in ((2,),(3,),(4,),(2,2),(2,3)):
    check_cross(shape)
print("incidence shapes, full image sums, Walsh models",count,3*small,15)

```

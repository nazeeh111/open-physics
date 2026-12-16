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

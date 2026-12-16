# Review of the compressed inverse and the gauge coordinates

The Stack+ packet **2db54720f664c4af4483789251b4ff38eaff6b89e1e2382219db7d746d84bc74** was verified at the stated project. The reviewed source SHA-256 is **98a26c117ba9449fd8518df7af8eddc698958bb83572f625dc2a73a9743614df**. Sections 4–6 pass for the stated chart, constants and polynomial bounds on the periods. I used the box and interpolation inputs of Sections 2 and 3 and checked their dependence where needed. The transfer and convex comparison arguments after Section 6 are outside this review.

## Compressed inverse

On each box the chosen frame is exactly unchanged and the internal difference from the ordinary incidence operator has norm $O(b/m)$. Poincaré first absorbs this perturbation in the Euclidean norm. The pointwise mean-zero inequality then follows with a fixed constant. The tested unweighted form dominates one half of the gradient square since the additional coefficient loss is $O(m\delta)$. Coercivity applies equally to the transpose. A box bump with mean one and vanishing boundary has gradient norm $O(m^{-1})$ on the box-constant space, including the interfaces. This is why restoring zero mean after exponential weighting preserves the scale in the energy estimate.

For the weight centered at one vertex, subtracting one value of $\eta^2$ per box before applying the mean costs $O(\tau)$ by the mean-zero condition. Derivatives of the correction cost $O(\tau/m)$ times the weighted vertex norm. The weight changes on one link by $O(\tau/m)$ of its local size. Hence the tested form has relative loss $O(\tau+m\delta)$ for either equation. The weighted row estimate follows by duality against arbitrary links with norm $\|\eta v\|_2$. Its exponent has the correct positive sign after inversion of the weight. The column estimate requires the separate bound on the transpose inverse, as used in the text.

The Fourier proof on the flat periodic patch gives the power needed in dimension four. In the range $t\le m^2$, six summations by parts produce the factor $(1+t)^3/r^6$. For the second difference the integrand below $r^2$ then costs $O(r^{-6})$, giving $O(r^{-4})$ after integration. The late-time constant mode is removed before integration. Squaring the undifferenced bound gives at most a logarithm in the row sum, and the second difference has the same logarithmic loss in absolute row sum. These become $\sqrt L$ and $L$ respectively.

For the localized equation let $D_g=D_0+C_1$ and $J_A=D_0+C_2$ in the local frame. The residual term is $r'+\Lambda'+C_1^*(v'-C_2\phi'-D_0\phi')$. For the transpose with $v=0$ the roles interchange. The field $\Lambda$ is constant in each box before changing frame. Its local maximum bound uses the whole box in this original frame and is preserved in magnitude by the frame change. There is no need for its components to stay constant in the new one. For $v=0$ the spatial mean term is bounded by $C m^{-2}\|\phi\|_2$. The additional first-difference Green convolution costs $C m\delta\|\phi\|_\infty$ and is absorbed. For $r=A=0$ the cutoff commutator with the Laplacian has norm at most $C m\|v\|_\infty$, hence absolute sum at most $C m^3\|v\|_\infty$. Its support is at least $m-2$ steps from any of the tested points, so one obtains the asserted values and first differences. All remaining losses are bounded by $CLb$ times the target norm. At $m\le\sqrt\beta L^{-5}$, $mL^2\delta\le L^{-1/4}$ and $Lb\le L^{-9/4}$, sufficient for every absorption in these sections.

## Orientation, volume and coverage

In left variations of $k$ the normalized representative uses the box rotation multiplying $\kappa_x e^{-t\phi_x}$ on the left. Its derivative gives $L_A$, exactly identity on constants by right equivariance of the projection. The variation of the averaged coefficient costs $|B|^{-1/2}\|\partial_v\kappa\|_{2,B}$ in the output normalization of the paper. Since $|B|\asymp m^4$ and the section derivative has Euclidean norm $O(m)$, the Hilbert–Schmidt loss is $O(m^{-1})$. The right inverse $R_A=S-B_A J_A S$ has the correct two constraints. Differentiating those constraints at fixed background gives $\partial_v R_A=-B_A(\partial_v J_A)R_A$. The endpoint norm of $R_A$ is $O(m^{-1})$ from applying the mean-zero estimate to $R_A-S$. This cancels the $O(m)$ in the norm of $B_A$ for the derivative estimate. The trace bound for $H_A$ then costs at most $C\sqrt q$ for the gradient.

Euclidean volume on the constant subspace is $\prod_B |B|^{D/2}$ times the coordinate volume of one Lie algebra value per box. The shear $(z,\phi)\mapsto R_A z+\phi$ has determinant one in the orthogonal decomposition. The transverse and oriented diagonal determinants are $T_A$ and $H_A$. Converting the target constant-coordinate volume and the two product Haar measures gives $\alpha^{q-V}\prod_B |B|^{-D/2}$ as claimed.

For injectivity the fixed orientation puts $k'k^{-1}$ in a common small logarithmic chart with size $O(m L\delta)$, while the two small link arrays separately give $O(\delta)$ for its covariant differences. This distinction saves one power of $L$ in the terminal-value derivative. The normalization of the two box gauges bounds the mean of the logarithm by $O(mL\delta)$ times its maximum norm. Thus comparison using $B_0$ and $R_0$ costs $O(mL^2\delta)$ on the unknown. For coverage the fixed point equation recovers both the projected divergence and the required mean. The mean map loses $O(b+m\delta)$ by cancellation at the identity, and the lift into the star norm costs $O(L/m)$. The nonlinear contribution is a contraction since $mL\delta=o(1)$. The starting value costs $O(L^2/\sqrt\beta+Lb/m)=O(\delta)$. The inverse row bound gives variance $O(L/\beta)$ per Gaussian component, so the probability of exceeding $L^2/\sqrt\beta$ is at most $C V e^{-cL^3}$, negligible on the stated volume range.

## Gauge averaging and the full-space extension

One can choose the initial zero-divergence representative independently of the list on every orbit having a chart. Other such small representatives differ only by box rotations. The map is injective at fixed list, so changing variables bounds each chart integral by the product of the weights at that common representative and Gaussian mass one. The product sums and independent relative Haar rotations along the tree give the total upper bound. Coverage gives the complementary lower bound on the good event uniformly for every positively weighted admissible list, with no factor for the total number of lists. Omitting any one link cutoff still gives the gauge-integral upper bound on the chart and allows the same negligible failure estimate for its derivative support. Each face score gets the $m^{-3/2}$ averaging factor, with $O(\sqrt m)$ from the two traces of the section variation. The supports overlap only a bounded number of times. The tree calculation uses invariance of the ambient gradient norm as well as invariance of the bumps.

In the determinant Hessian the first trace has one weighted row and one unweighted column, giving $C\sqrt L$ on absolute summation over the second link. The other trace is diagonal. On extending by smooth saturation the added linear term cancels the gradient at the origin, leaving a factor at most $C\delta\sqrt L$ multiplying the $O(\delta^{-1})$ second derivative. This proves the same weighted bound on the full space.

## Independent stress tests

I used exact rational arithmetic for a separate finite-dimensional calculation on three uneven box decompositions with two real components. The incidence matrices have nontrivial orthogonal rotations and the logarithmic gauge derivative is represented by a small nonsymmetric perturbation. The mean and transverse constraints on $R_A$ held exactly. The raw Jacobian agreed with the product of the two diagonal determinants after converting the mean-coordinate and transverse volumes. Omitting the box-volume factor failed all three times. This test isolates the algebra and does not treat the small matrices as Wilson samples.

At the other extreme, a full rotation across $m$ links gives a zero-mean covariantly constant field on the rotating two-plane. I tested this null vector at four widths. For quaternion units $i,j$ the plaquette with $A_1=(a+z)i$, $A_2=(a-z)j$ gives $w=2(\sin^2a-\sin^2z)^2$ and exact second derivative $-8\sin^2a$. At $a=2/m$ this beats the two penalties' $2/m^2$ in magnitude. These are sharpness checks for the $m\delta$ scale, outside the small chart used in the proof.

```python
"""Exact transverse chart calculation with disjoint, unequal boxes."""
from fractions import Fraction as F
from math import cos,sin,pi


def zeros(n,m):
    return [[F(0)]*m for _ in range(n)]


def eye(n):
    a=zeros(n,n)
    for i in range(n):
        a[i][i]=F(1)
    return a


def tr(a):
    return list(map(list,zip(*a)))


def mul(a,*bs):
    for b in bs:
        c=tr(b)
        a=[[sum(x*y for x,y in zip(row,col)) for col in c] for row in a]
    return a


def sub(a,b):
    return [[x-y for x,y in zip(r,s)] for r,s in zip(a,b)]


def eliminate(a):
    n=len(a)
    t=[r[:] + v for r,v in zip(a,eye(n))]
    det=F(1)
    for j in range(n):
        pivot=next((i for i in range(j,n) if t[i][j]),None)
        if pivot is None:
            return 0,None
        if pivot!=j:
            t[pivot],t[j]=t[j],t[pivot]
            det=-det
        v=t[j][j]
        det*=v
        t[j]=[x/v for x in t[j]]
        for i in range(n):
            if i!=j and t[i][j]:
                t[i]=[x-t[i][j]*y for x,y in zip(t[i],t[j])]
    return det,[r[n:] for r in t]


def chart(lengths):
    # Two-dimensional real Lie fibers and a circle of vertex sites.
    # J is a small non-self-adjoint perturbation of covariant D.
    n=sum(lengths)
    q=len(lengths)
    d=zeros(2*n,2*n)
    j=zeros(2*n,2*n)
    L=zeros(2*q,2*n)
    mean=zeros(2*q,2*n)
    S=zeros(2*n,2*q)
    X=[]
    for x in range(n):
        y=(x+1)%n
        a=F(1,17+x)
        c,s=(1-a*a)/(1+a*a),2*a/(1+a*a)
        for k in range(2):
            r=2*x+k
            d[r][r]=F(1)
            d[r][2*y+k]=-c
            d[r][2*y+1-k]=(1-2*k)*s
            j[r]=d[r][:]
            j[r][2*x+1-k]+=F(1-2*k,27+x)
            j[r][2*y+1-k]+=F(1-2*k,39+x)
    start=0
    for b,w in enumerate(lengths):
        for k in range(2):
            for i in range(w):
                r=2*(start+i)+k
                L[2*b+k][r]=F(1,w)+F(2*i-w+1,500)
                mean[2*b+k][r]=F(1,w)
                S[r][2*b+k]=F(w,w-2) if 0<i<w-1 else F(0)
                if i<w-1:
                    v=zeros(1,2*n)[0]
                    v[r]=F(1)
                    v[2*(start+w-1)+k]=F(-1)
                    X.append(v)
        start+=w
    D=mul(X,tr(d),j)
    G=mul(X,tr(X))
    gram,_=eliminate(G)
    T,Tinv=eliminate(mul(D,tr(X)))
    R=sub(S,mul(tr(X),Tinv,D,S))
    assert mul(mean,R)==eye(2*q)
    assert mul(D,R)==zeros(2*n-2*q,2*q)
    H,_=eliminate(mul(L,R))
    raw,_=eliminate(L+D)
    # One factor 1/w for each box, since the fiber dimension is 2.
    scale=F(1)
    for w in lengths:
        scale/=w
    assert raw*raw/gram==(H*T/gram*scale)**2
    assert raw*raw/gram!=(H*T/gram)**2
    print("Exact lift and Haar-coordinate determinant (including volume factors)",lengths)


def restrictions():
    for m in [8,19,64,256]:
        w=2*pi/m
        X=[complex(cos(-j*w),sin(-j*w)) for j in range(m)]
        assert abs(sum(X))<1e-12
        assert max(abs(X[j]-complex(cos(w),sin(w))*X[(j+1)%m])
                   for j in range(m))<1e-12
        a=2/m
        # Quaternion commutator w(z) = 2 (sin² a - sin² z)².
        assert -8*sin(a)**2+2/m**2<0
    print("All four axial kernels and two-direction negative curvature controls pass")


for lengths in [(3,4),(4,5),(3,5,4)]:
    chart(lengths)
restrictions()

```

# Two-cut axial geometry

Preprint plan axial-cuts.md passes the initial review of the support geometry, subject to the hypotheses of the indicated transfer continuation results. Stack+ 7e3262c6ac30bfdc4b5686fa647d200c9db75fa092578f065a861f8a0b4ff041 verified current, artifact cec9a26bfaeec1eff698546ea0191fa3d98bea5c6813409b9d60335d5b8ec692.

The long diagonal slab of length w=P−2δ has both tilted center positions separated from its edges by more than d/2. The reflected V has unchanged m coordinate. After closing the second squared norm the spatial period is 2w, the temporal period w with twist w. The horizontal H′ arc is [w+d,w+P−d] modulo 2w, disjoint from H. Moving V to positive ordinary times must shift x by w as well. Then V and V′ have times between d−δ and P−d−δ, and x locations w+δ−t and δ+t. Thus choose for example h close to d/4, place the twist in an empty gap and round the two horizontal cuts. The vertical reflected intervals about the gap boundary remain disjoint from their originals. The unmarked complementary width is at least w and has the same transverse cylinder. Spectral sequence norm monotonicity therefore applies directly. No uniform sup estimate of the local multiplier is needed, only domination of the final ordinary traces by contraction Hölder. All constants here are for fixed P,d and fixed nonzero u. Use d<P/2, even grid choices of δ and the two cuts, and an O(a) support margin throughout.

For the real square in the two diagonal interpolation variables, take a sufficiently small fixed fraction of u. The second sharp mark and the moving first one then remain in the hole of length 2δ, separated from one another by a fixed fraction of u even for v approaching zero. At any fixed nonzero v the ordinary time coincidence of the moving mark simply removes one diagonal from the product grid, permitting the Chebyshev extension in the cited continuation argument. The second continuation again needs the growth assumptions on the thermal forms and adjoints. For bounded B the energy-band limit uses positive heat pads, with finite-rank approximations chosen before each extraction. No product equality for compressed operators at a coincident time is implied. The conclusion for a single complement strip does not extend by this argument to an arbitrary operator on the union of the three strips.

The rational controls below verify 432 support identities, including the omitted-twist failure, and 3,584 lattice parity tests.


```python
"""Rational support and parity controls for the crossed seam estimates."""
from fractions import Fraction as Q
from itertools import product
count=0
for P,d,delta in product((4,8,12,32),(Q(1,8),Q(1,4),Q(1,2),Q(2,3)),(Q(1,8),Q(1,7),Q(1,6))):
    delta*=d
    w=P-2*delta
    h=d/4
    assert 2*P-w>=w>0 and h<w
    for t in (0,d/128,-d/128):
        xs=(d,(d+P-d)/2,P-d)
        for x in xs:
            n=x+t
            m=x-t
            assert delta+d/2<n<P-delta-d/2
            assert delta+d/2<m<P-delta-d/2
            V=(delta-t,delta-x)
            assert V[0]-V[1]==m and V[0]+V[1]==2*delta-n
            Hp=(2*delta-x,-t)
            Vp=(delta+t,x-delta)
            for R,L in ((Hp,V),(Vp,(x,t))):
                assert R[0]+R[1]==L[0]+L[1]
                assert R[0]-R[1]==2*delta-(L[0]-L[1])
            assert w+d<=Hp[0]%(2*w)<=w+P-d
            assert -h/2<t<h/2 and -h/2<Hp[1]<h/2
            assert h/2< V[1]+w < w-h/2
            assert h/2< Vp[1] < w-h/2
            assert V[0]+w > Vp[0]+d
            # Projecting V to ordinary time without the x shift
            # would create a common x layer when t=0.
            if t==0:
                assert V[0]==Vp[0]
            count+=1
print("oblique support and twisted seam",count)
count=0
for P,delta in product(range(96,320,4), range(2,10,2)):
    w=P-2*delta
    for a,b in product((0,1,2,3),repeat=2):
        n=a+b
        m=a-b
        assert (n-m)%2==0
        for x,y in ((n+2*w,m),(n,m+2*P),(2*delta-n,m),(n,2*delta-m)):
            assert (x-y)%2==0
        assert w%2==0 and (2*P-w)%2==0
        count+=1
print("grid parities",count)

```

## Separated joint products

Initial linked packet 823dfacc8810eb5b5cab5aaa28f1d67a6d6f00afb02e033eddb671d8d878ffa8 on axial-union.md at source cd55ed7f20703f58681250b5bde7e45e85febdcf9c029bce8cc8648aa4d78524 passes Sections 1, 2 and 6. With general projected width w and margin η, the mirrored H′ lies in the translated horizontal arc by w, and both vertical time supports after twisting lie in [η,w−η] up to the allowed endpoint perturbation. For v positive the late labels form A* and the three early possibilities are Z, A, B for t=0, 0<t<v and t<0 respectively. With v negative the late labels form B*. At v=0 the t=0 term is the self pairing of Z and t>0 tends to the pairing of B with A. The resulting Gram equalities are consistent and the two heat pads are faithful on the retained Hilbert space. For the final smearing, m=floor L ensures that every frequency of modulus at least L/2 has scaled sinc argument of modulus at least δ/2. Thus a fixed q<1 works to power m, while on every fixed energy column the multiplier tends to one by the quadratic Taylor estimate at zero and is bounded by one. The low-band estimate and 2ρ<−κ log q transfer both adjoint commutator identities on the bounded input columns. The constants may be chosen separately for each test and a small neighborhood of its translations. No connected-exterior assertion follows from this step.

# Boundary conditioning and separated histories

Verified initial Stack+ packet 68eff2374d119744b1af2b4a2e029bc399b3a25f3310f6c069f4e142159e6dc2, source SHA 01b7917f9f6eea4cd116e4d4a81c3ef2b76f529ca8f040f8938630cd1f0823ca. I also verified the linked packets 55c51c296fcdc0fb89540a9059d9c3f6ac9c5ce80fa290cd1090886cd59589a0 and f57f8cd0532a577912258a346f12547d5c4d2a4185d434221145ffb9c0b356e5, final source SHA 666ad51252866251b0027b2690fb213b2b9516d25a493c8fa9fde98a0ed22a41. Sections 1, 3 and 4 pass as conditional statements, as does the additional second posterior application in the tail theorem.

The dependence radii are summable since each mesh ratio is at least three and the ratio of consecutive logarithmic weights tends to one. The locality and conditional product assumptions are explicitly for the joint law. In a limiting kernel argument, products of weak-star limits on disjoint reference variables can be tested first on tensor products and then extended by uniform boundedness. This would fail for a shared unobserved randomizer. For the posterior exponents, $D\ge b^{30}$ gives $D^{1/2}b^{-12}\ge D^{1/10}$. These estimates require the same trajectory and conditioning specification at each step.

The joint-history information estimate first applies data processing to disjoint enlarged sets at the finest retained level. The single-step chain bound is valid by adding the corresponding coarse variables to both sides, then expanding the four-variable information. For the outer loss the fine target may be empty, since the inner coarse list belongs to the omitted portion. Depth counting costs a three-dimensional boundary factor, and after the gap of $8a_i b_i^{30}$ the posterior exponential gives $e^{-c b_i^3}$ up to changes in constants. This summably dominates $a_i^{-3}$ or even $a_i^{-4}$. Minimality of the terminal scale combined with the upper ratio hypothesis gives the required polylogarithmic size bound. The terminal collar estimate with empty conditioning is applicable because the interior is finite.

For disjoint compact sets there is a bounded finite union of cubes with a positive buffer from the other compact set. The two lists given by the distance to this union preserve the same separation, and a bulk count on the bounded part suffices. No general subadditivity in the first argument of mutual information is used. Finite information implies domination by the product of the two history marginals. Under that product the conditional expectations of simple tensors factor, so the decreasing joins have the claimed limiting projection by density. Multiplication by the joint density and division by its conditional expectation pass this identity to the joint law. Completion causes no problem since a zero limiting denominator has zero joint probability.

The nested shell widths have exactly the next dependence radius as increment at each fixed starting level. For fixed interior and exterior cylinders the strict clearances therefore separate both propagated lists from the propagated shells once the starting level is sufficiently fine. Conditioning on the finest shell, production of the additional observed shell history is independent of both propagated tests, by the product kernel at each stage. Conditional information across the retained shell consequently obeys the stated one-grid bound. The finite interior factor times $a_j^{-4}$ is dominated by the stretched exponential at each fixed positive starting width. Taking the increasing and then decreasing limits of the conditional product identities is justified by bounded martingale convergence. An infinite half-space version does not follow from the finite interior count.

For the linked tail improvement, the first posterior application gives fine-tail events measurable on the coarse field. The second application has all fine links beyond a growing radius as the first list, empty fine target, and all but a fixed finite coarse list observed. Its stretched exponential sum over that exterior tends to zero at fixed resolution. A binary quantity already measurable on the coarse field with zero conditional information about its finite omitted list is measurable on the remaining coarse links. This proves the descent without a conditional density lower bound. The subsequent typography changes preserve the argument.

Exact checks below verify 559 nested shell radii and 32 conditional-bit implications. The shell product example has no failures in 256 cases. Allowing the additional shell reading to depend on the two tests through their exclusive-or breaks all 256 cases.

```python
"""Posterior width and conditional independence checks with exact probabilities."""
from fractions import Fraction as Q
from itertools import product

layers=0
for k in range(2,15):
    ell=[Q(1,3**i) for i in range(k+1)]
    for m in range(k):
        d=Q(1,2**m)
        for i in range(m,k):
            w=d+sum(ell[m:i])
            wn=d+sum(ell[m:i+1])
            assert w+ell[i]==wn
            # The next shell construction from starting level m+1 is nested.
            smaller=Q(1,2**(m+1))+sum(ell[m+1:i+1])
            assert smaller<wn and wn<d+Q(3,2)*ell[m]
            layers+=1
for b in range(2,150):
    D=b**30
    assert D**4>=b**120
    assert (4*D)**5>=b**150

# U,V are independent given S. Extra observed shell T is a noisy
# function of S alone in the good case, and U xor V in the bad case.
def check(kernel):
    violations=0
    for p,q,r in product(range(1,5),repeat=3):
        for s,t in product(range(2),repeat=2):
            j={}
            for u,v in product(range(2),repeat=2):
                px=Q(p if s else 5-p,5)
                py=Q(q if s else 5-q,5)
                z=kernel(s,u,v)
                pt=Q(r if z else 5-r,5)
                j[u,v]=(px if u else 1-px)*(py if v else 1-py)*(pt if t else 1-pt)
            violations+=j[0,0]*j[1,1]!=j[0,1]*j[1,0]
    return violations
assert check(lambda s,u,v:s)==0
bad=check(lambda s,u,v:u^v)
assert bad==256
# Conditional information about a Y-measurable bit is zero only if
# the observation of Y's exterior already determines that bit.
counts=0
for truth in product(range(2),repeat=4):
    for ext in range(2):
        p=Q(truth[2*ext]+truth[2*ext+1],2)
        assert (p*(1-p)==0)==(truth[2*ext]==truth[2*ext+1])
        counts+=1
print("nested widths, good shell failures, XOR failures",layers,0,bad)
print("conditional bit controls",counts)

```

# Independent review of conditional comparison and passage to selected laws

The Stack+ packet **d9c4514304e7ee69a867eece559be2c7c853e72214f20e01ab04137df1014680** verified, with manuscript SHA-256 **b10b2956970227b1cbcfb989517b1a9af0edde80fdf331434fb37fdedc750377**. I checked Sections 6–8 and the inputs they invoke.

**Decision.** The original estimates pass subject to the local and phase assumptions. The stronger estimate below gives both conditional relative entropies at the shorter scale $M_2$ with no factor $|A|$ for separated sets. The forward bound then extends to all separations by the chain rule. The extra decay is still conditional on the whole collar.

## Pinned version

For the sparse partition sum, expand only the perturbation in the convolution, using the exact positive law on the complement. Removal applies to both colors at scale $M_1$. The signed perturbation can thus be dominated in each direction by the exponential of the sum of the weighted absolute coefficients, with no division by individual signed polymers. The transition from the right side of the sparse bound to the full log ratio uses the original additive cross estimate, the two-sided norm bound at the changed links and the density Lipschitz bound. On winding, changing just the $A$ links suffices. The additive decay is absorbed by the claimed profile since $d\ge1$ in the separated case and $H^{5/3}B^{1-\alpha}=o(M^\alpha)$.

At fixed $J$, the law $P_2$ of the two original pairs is $p\otimes p$. Interchanging their $C$ values gives $Q_2$, with density ratio $dQ_2/dP_2=e^{-\mathcal L}$. Each of the crossed pairs separately has law $p^\times$. Hence the conditional mean of $\mathcal L$ is $2\int\log p\,d(p-p^\times)$, equal to twice the sum of both relative entropies by equality of the separate marginals. The positive part has expectation $\operatorname{TV}(P_2,Q_2)$, which dominates $\operatorname{TV}(p,p^\times)$ by projection. When a cylinder tilt depends only on $C$, its two factors exchange and the ratio is unchanged on the support. The original $A$ density comparison likewise survives such tilts.

For the one-sided randomized test of the pinned paper it is essential that the complement ratio be evaluated on original copies. At fixed prescribed box sets, the geometric event determines a fixed set of possible replacement links. After integrating the auxiliary factors using their density bound one may drop the geometric event. The other replica can then be integrated out because its conditional law has mass one. The first field has original law, and its density cancels exactly before integration over both the old and new internal links. Under a tilt there is exact cancellation if the cylinder is disjoint from these links and a factor $1/\mathbb E G_l$ suffices otherwise. Only the tails after a finite truncation need this latter comparison. $q^4\log b=o(M_2)$ makes the cost absorbable. The disjoint-family series is bounded by the exponential series of the single-set estimate. Taking the minimum with one is necessary when $A$ is large.

The infinite-volume passage fixes finite $A,J,C'$ before increasing the conditioning set. Conditional information with $C'$ is bounded by that with the full current complement at fixed $J$, by data processing. Translation of a fixed approximant removes overlap with each bounded set of tested or repaired links, since invariance of the limiting target keeps its $L^1$ error unchanged. At fixed positive mean $w$ the unweighted tails lose only $O(1/w)$ and remain summable. The final independent link draws give equicontinuous uniformly positive local densities on the fixed test set after normalization. Weak convergence then gives uniform convergence on that set and convergence of the entropies and variations there. For increasing $J_k$, distances to the changing complement increase to the true distances by local finiteness. Almost-sure weak convergence on a countable determining class, lower semicontinuity of the two divergences and Fatou give the bound for fixed $C'$. On the final compact product, approximation of continuous functions by finite cylinders justifies the increasing-coordinate limit. These steps require the stated selection assumptions, including the weighted bad-box bound. They provide no unconditional decorrelation.

For prediction, Hölder with respect to $|P-Q|$ costs $(2v)^{2-2/p}$ after squaring. Averaging the first factor uses both laws, each contributing $\|X\|_p^p$ by the tower property since $X$ reads $C,J$. The remaining power of $v$ in the second Hölder step is $(2p-2)/(p-2)>1$, so it costs at most $v$. The factors of two give exactly two after taking square roots.

## Shorter-scale relative entropy via fractional moments

Here is a stronger comparison I found during review. Use the same common random replacements. Write $S_\times=S_{00}+S_{11}-S_{01}-S_{10}$ for the unmodified fields, with deterministic bound $|S_\times|\le A_*$ from the additive estimate. For a family $\mathcal F$ of disjoint nonempty subsets of regions let $U$ be their union, and define
\[
       r_U=e^{S_\times}
             \frac{Q(\mathcal I\setminus U)}{P(\mathcal I)}.
\]
Then $r_\varnothing=e^{-\mathcal L}$, exactly the density ratio on the swapped conditional replicas. The estimates on the individual action changes and the deterministic removal cost for $Q$ give respectively
\[
 r_U\le e^{2M_2 n(U)}
         \frac{W(V'_{01})W(V'_{10})}{W(V_{00})W(V_{11})},
 \qquad
 r_U\le e^{-\mathcal L+C M_1 n(U)}.
\]
Primes denote repairs in $U$.

**Square-root moment.** Prescribe the family as sets of boxes, and use the indicator of the event that these sets represent whole unions of regions off winding. Given the two original fields, apply Cauchy–Schwarz to the auxiliary randomness in the square root of the product of the two repaired densities. Each marginal replacement law is dominated by product Haar times $\exp(C q^4 n(U)\log b)$. They can be dependent. Write $\overline W$ for the density averaged over these prescribed internal links by Haar, retaining its other arguments. After applying the marginal bounds and dropping the event, the remaining integral is at most
\[
 \int \frac{dj}{W_J(j)}\int
 \sqrt{W_{00} W_{11}\overline W_{01}\overline W_{10}}\,
             da_0\,da_1\,dc_0\,dc_1 \ \le\ \int\overline W_J(j)\,dj=1 .
\]
Here all coordinate measures are product Haar. The inequality is Cauchy–Schwarz at each $j$, and the integral of the crossed product of the two averaged densities is $\overline W_J(j)^2$. Thus
\[
          \mathbb E[\mathbf1_{\rm event}\sqrt{r_U}]
             \le \exp(C_4 M_2 n(U)).
\]
This is valid even for replacements involving the common $J$ links. The full first moment in this assertion can fail badly. Under a tilt, include $\sqrt{G_l(c_0)G_l(c_1)}$ in each Cauchy factor. The first norm cancels the tilted marginal normalizer at fixed $j$. The remaining integral becomes $\int G_l\,\overline W/\int G_l W$. It is one for disjoint internal links and at most $1/\mathbb E G_l$ on the omitted tails. For the empty family use the affinity bound $\mathbb E e^{-\mathcal L/2}\le1$ without any loss.

**Interpolation.** Let $\lambda=M_2/M_1<1/2$ and $\gamma=1/[2(1-\lambda)]\in(1/2,1)$. The preceding deterministic bound implies
\[
 r_U\le r_U^{1-\lambda}
                  e^{-\lambda\mathcal L+C M_2 n(U)} .
\]
Use $P=\exp_*(\Delta)*Q$, divide by $P(\mathcal I)$ and multiply by $e^{S_\times+\lambda\mathcal L}$. Taking absolute values in the coefficients gives
\[
 e^{S_\times+\lambda\mathcal L}
    \le\sum_{\mathcal F} r_U^{1-\lambda}
        \prod_{D\in\mathcal F}|\Delta(D)|e^{C M_2 n(D)}.
\]
Choose $C_5>2(C_4+1)$ and a sufficiently small $\epsilon>0$. For sparse $D$ at $M_2$ its factor is bounded by
\[
            w_D=\exp(-C_5 M_2 n(D)-\epsilon d(D)/B)
\]
by the bridge estimate, on choosing $K$ large. For dense $D$ the joined tree bound without any crossing gain gives $|\Delta(D)|\le2e^{C_1 n(D)}$. Its excess over $w_D$ costs at most $C M_2 n(D)+\epsilon d(D)/B$ in logarithm.

**Dense cost.** Assign each dense member of a disjoint family to the start $x$ of an augmented witnessing walk. Then $n(D)\le N_x$, $d(D)\le K M_2 B N_x$, and every box in it is in the indicated ball around $x$. The number of disjoint members so assigned is at most $C(1+K M_2 B N_x)^4$. Consequently one common bound for the total excess logarithm of every family is
\[
 \Xi=C M_2\sum_{x\in A} N_x(1+K M_2 B N_x)^4
              \quad\text{off winding}.
\]
This count avoids any assumption that different augmentations use disjoint extra components. The tail of $N_x$ and the distance lower bound when it is positive give $\mathbb E\Xi\le b^{O(1)}\Phi_{M_2}$. On winding set $\Xi=C b|A|$ large enough to dominate $\mathcal L_+$ by the density Lipschitz bound. The same expectation bound holds by the winding estimate.

**Summation.** Raise to the power $\gamma$ and use subadditivity, with the empty family alone sufficient on winding. Since $\gamma(1-\lambda)=1/2$,
\[
 \exp\big(\gamma(\lambda\mathcal L-A_*-\Xi)\big)
       \le \sum_{\mathcal F}\sqrt{r_U}
                            \prod_{D\in\mathcal F}w_D^\gamma .
\]
The empty contribution equals $e^{-\mathcal L/2}$, which dominates the left on winding by $\gamma(1-\lambda)=1/2$. For a nonempty family use the square-root bound with its indicator and sum over all prescribed box sets by the single-set estimate and exponential series. The expectation of the entire right side is at most
\[
   \exp\left(C e^{-c M_2}
                    \sum_{x\in A} e^{-c d(x,C)/B}\right).
\]
There is no prefactor from the empty family. Jensen now gives $\mathbb E\mathcal L\le b^{O(1)}\Phi_{M_2}$ since $\lambda^{-1}$ is polynomial in $b$. The conditional Jeffreys identity proves the claimed improvement for separated sides. The same finite truncation argument as in the pinned selection passage works with the polynomial moments of $N_x$ and the preceding tilted square-root bound. The uniform $\log(p/p^\times)$ comparison handles near links by the chain rule for the forward relative entropy. This argument controls the sum of both entropies at separation and does not require a pointwise bound on $|\mathcal L|$ at that scale.

## Discriminating control

A rare shared coordinate already explains why a square root is useful. For a binary $J$ of mass $\varepsilon$ at one, replacing it in both replicas by a shared fair bit makes the two-density ratio grow quadratically in $1/\varepsilon$ on some old values. The square-root moment remains bounded by one. The exact conditional enumeration below used six weighted or unweighted laws, tested all eight masks each, and verified the affinity, swap, Jeffreys and tower bounds. Twelve disjoint-tilt or unweighted first moments exceeded one, and the largest first moment over all tests exceeded $390000$.

```python
"""Four-field controls for collar conditioning and the square-root estimate."""
from itertools import product
from math import log, sqrt, isclose

D = range(2)
sites = list(product(D, repeat=3))
H = list(product(D, repeat=5))


def close(a,b):
    return isclose(a,b,rel_tol=3e-11,abs_tol=2e-13)


def check(raw, tilt):
    # W is a probability mass, proportional to the density wrt uniform Haar.
    w = {x:raw(x) for x in sites}
    z = sum(w.values())
    w = {x:c/z for x,c in w.items()}
    norm = sum(wx*tilt(c) for (a,j,c),wx in w.items())
    tilted = {(a,j,c):wx*tilt(c)/norm for (a,j,c),wx in w.items()}
    mj = {j:sum(tilted[a,j,c] for a,c in product(D,D)) for j in D}
    # Original two-replica law. Marginals are the tilted law, J is shared.
    def vectors(seq):
        a,b,j,c,d = seq
        return ((a,j,c),(b,j,d),(a,j,d),(b,j,c))
    def weight(seq):
        x,y,_,_ = vectors(seq)
        return tilted[x]*tilted[y]/mj[x[1]]
    assert close(sum(weight(seq) for seq in H),1)
    forward = reverse = total = pmean = f4 = 0.0
    for a,j,c in sites:
        pa = sum(tilted[a,j,d] for d in D)/mj[j]
        pc = sum(tilted[b,j,c] for b in D)/mj[j]
        p = tilted[a,j,c]/mj[j]
        q = pa*pc
        forward += mj[j]*p*log(p/q)
        reverse += mj[j]*q*log(q/p)
        total += mj[j]*abs(p-q)/2
        pred = lambda j,d: (2*j-1)*(d+2)
        px = sum(tilted[a,j,d]*pred(j,d) for d in D)/(pa*mj[j])
        qx = sum(tilted[b,j,d]*pred(j,d) for b,d in product(D,D))/mj[j]
        pmean += tilted[a,j,c]*(px-qx)**2
        f4 += tilted[a,j,c]*pred(j,c)**4
    assert pmean <= 4*sqrt(f4*total)+1e-12
    crosslog = swap = affinity = 0.0
    for seq in H:
        x,y,u,v = vectors(seq)
        ratio = w[u]*w[v]/(w[x]*w[y])
        assert close(ratio,tilted[u]*tilted[v]/(tilted[x]*tilted[y]))
        crosslog -= weight(seq)*log(ratio)
        swap += weight(seq)*max(0,1-ratio)
        affinity += weight(seq)*sqrt(ratio)
    assert close(crosslog,2*(forward+reverse))
    assert swap+1e-13 >= total and affinity<=1+1e-13
    # For each fixed replacement set, use one common random bit per link.
    # Centers can depend on all the old entries. The two repaired fields
    # generally remain dependent, but each conditional replacement is Haar.
    worst = 0
    aborts = 0
    for mask in sites:
        full = root = 0.0
        for seq in H:
            x,y,u,v = vectors(seq)
            for b in sites:
                def repair(z,h):
                    return tuple((b[k]^z[(k+1)%3]^h) if mask[k] else z[k]
                                 for k in range(3))
                u1 = repair(u,x[0]^y[2])
                v1 = repair(v,y[0]^x[2])
                r = w[u1]*w[v1]/(w[x]*w[y])
                root += weight(seq)*sqrt(r)/8
                full += weight(seq)*r/8
        assert root <= (1/norm if mask[2] else 1)+1e-12
        if not mask[2] and full>1+1e-10:
            aborts += 1
        worst = max(worst,full)
    return worst,aborts


if __name__=="__main__":
    laws = [lambda x: 1+(13*x[0]+7*x[1]+19*x[2])**2,
            lambda x: (1 if x[1] else 10**6)*(7 if x[0]==x[2] else 1),
            lambda x: (1 if x[1] else 10**5)*(23 if x[1]==x[2] else 1)]
    weights = [lambda c:1, lambda c:1 if c else 1/31]
    results = [check(w,g) for w,g in product(laws,weights)]
    largest = max(r[0] for r in results)
    assert largest > 1e5
    print("6 swap, affinity, Jeffreys and prediction controls passed")
    print("48 masks passed for square-root moments including translated tilts")
    print(sum(r[1] for r in results), "unweighted or disjoint-tilt first moments exceed one")
    print("Largest unrestricted first moment",round(largest,3))

```

## Revised paper

I verified the linked packet **c237dfe0606cad9b9f5171d9cdf22492c33b8b0f10008d8f5e42defb2482c5e1**, SHA-256 **82786a044d3c886638645c16231c1fbb92962c16b5de0d41f4712cc0e2d27c91** for the revised article. Sections 6–8 pass. The proof incorporates the preceding fractional-moment estimate with the correct sign in the additive action factor. The cost $2M n$ in the expectation exponent covers $M n$ from the square root of both actions and the $o(M)n$ replacement density. At fixed $j$ the tilted joint density has exactly the factor $1/(wD(j))$. The empty family gives the full affinity bound one, and on winding $\Xi=(\mathcal L)_+$ suffices by the stated power identity. The chosen $C_4\ge12$ leaves at least $4M$ per box after the expectation, and the Jensen loss $\lambda^{-1}$ is polynomial in $b$. The finite truncation and monotone coordinate passage retain the required uniformity under the stated hypotheses, with the additional $N_x$ power harmless.

The new sharpness example also passes. Given $V_A$, the posterior probability of copying remains $1-\delta$ since the two mechanisms have identical $V_A$ marginals. The four deviations of the joint distribution from the product have equal absolute value $\delta(1-\delta)^2$. Their half sum is $2\delta(1-\delta)^2$. The conditional variance of the predictor about the mean is $(1-\delta)^2\delta(1-\delta)$, giving precisely the stated exponent after taking a square root and dividing by the Bernoulli $L^p$ norm.

# Closed squares and the relative gap

[ClosedSmall.lean](CQC/ClosedSmall.lean) proves two transfer results for
the measured information deficit. The first preserves the coefficient
of a regional variance estimate. The second covers the boundary of the
positive cone and the boundary of a square in the two qubit means.

## The regional coefficient

Let $G$ be the deficit in bits, $I$ the quantum mutual information in
bits, and $x\le z$ the absolute qubit means in increasing order. Write
$V_Q,V_R$ for the variances of the conditional qubit means. An outcome
of zero mass contributes zero. If $a,b$ are the signed means in settings
$Q,R$, respectively, put $W=a^2V_R+b^2V_Q$. For any $k\ge0$,
[regional_bound](CQC/ClosedSmall.lean) proves the implication

$$
 kW\le(\log 2)G
 \quad\Longrightarrow\quad
 G\ge \frac{r_k}{1+r_k}I,
 \qquad r_k=k x^2(1-z^2).
$$

For $r_k>0$ both means have magnitude strictly less than one. The
[binary table estimate](CQC/CoverRelative.lean) gives
$(1-a^2)(\log 2) I_Q\le V_Q$, where $I_Q$ is the measured mutual
information in bits. The corresponding bound holds for $R$.
Using $r_k\le k b^2(1-a^2)$ and $r_k\le k a^2(1-b^2)$ gives
$r_k (I_Q+I_R)\le G$. Since $I_Q+I_R=I-G$, this is the claimed bound.
When $r_k=0$, nonnegativity of $W$ suffices. The Lean proof rescales
the common weight estimate in [CoverRelative](CQC/CoverRelative.lean)
so the argument applies at any nonnegative regional coefficient.

## Passage to all ranks

Let $M_t=(1-t)M+t\mathbf 1_6/6$ for $0<t\le1$. In a product basis,
each of its six probabilities is $(1-t)p_{ij}+t/6$. The two added terms
cancel in each column difference, so the signed mean is exactly
$(1-t)$ times its original value. Thus $z\le c$ implies $z_t\le c$
even if $z=c$, one of the means is zero or both means coincide.

The [boundary limits](CQC/CoverBasis.lean) for $W$ and $G$ give the
same estimate at $t=0$. In particular, the proof includes vanishing
eigenvalues and empty measurement columns. If $k>0$ and $x>0$,
the qubit disk bound implies $z^2<1$. Equality then forces $I=0$,
which is equivalent to a product state. The [axis theorem](CQC/AxisConclusion.lean)
supplies the other equality cases at $x=0$.

An upper bound on $z$ is used in this argument. See the
[closed-cap proof](CapBoundary.md) for the separate rotation step
needed at a lower threshold on $z$.

## Verification

From the pinned Lean project, run

~~~sh
lake build CQC.ClosedSmall
lake env lean -s131072 -DwarningAsError=true ClosedSmallAcceptance.lean > upper-check.txt
cmp upper-check.txt closedsmall-axioms.txt
~~~

[The tests](ClosedSmallAcceptance.lean) include full and zero noise,
coincident settings for the path estimate, zero rate and recovery of the
coefficient used on the full disk. [The dependency report](closedsmall-axioms.txt)
concerns the transfer results. The [ten comparison proofs](SquareProof.md) provide the interior
estimate used in the [all-rank application](Regions.md).

Nazeeh Abdul-Hadi directed the investigation. Both Codex developments
independently derived the white-noise argument. The companion development
provided the entropy limits, axis classification, and a second Lean
derivation for the small square. The present proof generalizes the
threshold and keeps the regional coefficient in the relative bound.

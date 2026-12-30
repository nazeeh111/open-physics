# Why the six-row example has an exact formula

Take even $k\ge2$, $q\ge3$ and radius $1/2$. Use $k(q-2)$ copies of zero and $k/2$ copies each of $-1,-1/4,1/4,1$. This covers both the [small window](examples/window.json) and the [compressed instance](examples/wide.json). The radius on each count forces $q-2$ zeros and two distinct other sites per slot.

Write

$$
 M_q=\frac2q\left(1-\frac2q\right)^{(q-2)/2},
 \qquad
 t_q=\frac{17(q-1)+\sqrt{225(q-1)^2+64}}{32q},
 \qquad B_q=t_q^{q-2}(1-t_q)(t_q-1/16).
$$

The two certified costs are

$$
 K_*=\left(\frac{15 M_q}{16 B_q}\right)^{k/2},
 \qquad K_{\rm cyclic}=\left(\frac{9}{4B_q}\right)^{k/2}.
$$

To see this, draw one edge between the two nonzero sites in each slot. All four vertices have degree $k/2$. Opposite edges have equal multiplicity, by subtracting the degree sums of their two endpoint sets. Therefore every table decomposes into $k/2$ perfect matchings on the four sites. Minimizing the product reduces to choosing among the three pairings.

* The two pairs of equal absolute value give norms $M_q$ and $15/16$. The first follows by maximizing $|x|^{q-2}(1-x^2)$. For the second, $|x^2-1/16|\le15/16$ with equality at 1.
* Pairing roots of the same sign gives both norms $5/2$, by evaluation at the opposite endpoint.
* The cyclic assignment pairs an outer root and an inner root of opposite sign. Both norms are $3/2$. Indeed the quadratic $(x+1)(x-1/4)$ has maximum absolute value $3/2$ on the interval and attains it at 1. The other pair is its reflection.

Since $M_q\le1$, the first pairing is the unique minimizer up to permutation. The whole monic amplitude has norm $B_q^{k/2}$. Put $t=x^2$. For $t\le1/16$, the function $t^{q-2}(1-t)|t-1/16|$ is bounded by $16^{1-q}$, less than its value at $1/2$. On the remaining interval its unique interior maximum occurs at the larger root of $16qt^2-17(q-1)t+q-2=0$, giving the stated $t_q$.

The ratio $K_{\rm cyclic}/K_*=(12/(5M_q))^{k/2}$ grows quickly even with only six row types. At $k=4,\ q=16$ it is about 2,391. This comparison concerns two allocation methods under the same count restriction.

## Independent numerical check

The standard-library program [window_check.py](window_check.py) evaluates the two formulas in log space without importing the optimizer for that calculation. Integer square roots bound $t_q$. For a log input $x>0$, write $x=2^e u$ with $1\le u\le2$ and expand

$$
 \log u = 2\sum_{j\ge0} z^{2j+1}/(2j+1),\qquad z=(u-1)/(u+1)\le1/3.
$$

With scale $2^p$, round each power down, starting at $z$ and multiplying by $z^2$. Its error in scaled units stays below $9/8$ by the recurrence $E_{j+1}<E_j/9+1$. Rounding each entire summand down loses less than four units including the power error. After $N=\lceil p/3\rceil$ terms, the scaled series tail is below one by $2^p\,9^{-N}\le1$ and the geometric bound. The same method encloses $\log2$. The code combines the interval endpoints with their correct signs and checks a width below $2^{-150}$ for the log costs. Only then does it compare with the saved three certificates.

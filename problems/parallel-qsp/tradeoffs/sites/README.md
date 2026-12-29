# Balancing polynomial factors at moving root locations

Distribute the roots of a monic polynomial of degree $kq$ among $k$ slots of equal degree $q$. Each slot supplies a monic factor. The quantity $\mathcal K$ is the minimum product of the factors' maximum magnitudes on $[-1,1]$ divided by the maximum magnitude of the input on the same interval. Even a single exceptional site can force a loss of at least $(2q)^h$, where $h=\lfloor k^2/4\rfloor/k$.

## What is proved

Each distinct root is a site. Its mass is its multiplicity divided by $k$. The sites may move, merge in the limit or go to infinity. The number of slots may grow except where fixed explicitly.

* **Theorem 1.1** gives a bound for any number of sites and a second bound for a distinguished site holding at least half the copies. The additive error in the log bounds is at most $Ckr^2\log(2r)$ for an absolute $C$ and a site bound $r\ge2$.
* **Corollary 1.3** gives $\mathcal K\le C_r^k q^h$ for fixed $r$ if the mass away from one site is $O(q^{14/23})$. The constant can also depend on this mass bound. Assign the other sites to their nearer endpoint. A total mass of order $q^{2/3}$ suffices if the mass at the smaller end is $O(q^{1/\theta_k})$, where $\theta_k$ is in (1.4). At widths $2,3,4,6$ the smaller end needs no separate restriction. At width two no mass condition is needed.
* **Theorem 1.2** allows mass $O(q^{2/3})$ away from one site for fixed $k$ and up to six sites, with a constant depending on the width. More generally it covers both endpoint groups of size at most three, or one of size at most one, with fixed $k,r$.
* **Theorem 1.4** gives the sharp leading power at five or six sites when all but the two least frequent sites are real or satisfy the small imaginary-part bound (1.9). This bound allows arbitrary multiplicities. It does not give a bounded prefactor at fixed width.
* **Proposition 8.1** locates the optimal threshold in an auxiliary problem on two lists of upper bounds within $2/k$ of $23h/14-3/28$ for $k\ge19$. The lower bound concerns those lists. It does not establish a corresponding obstruction for polynomials.

The figures in the paper show the sufficient mass conditions, the phase shift behind the lower bound for two lists, the limiting shapes of two nearby maxima, and the signs of exchange prices at five equal maxima.

## Run the exact checks

Use CPython 3.12 with its standard library. Run from this directory or from `anc/` in the unpacked source archive.

```sh
python3 -BSO software/many_check.py
python3 -BSO software/fine_check.py
python3 -BSO software/verify.py
python3 -BSO software/translation.py
```

The programs need no input data files and use exact integer or rational comparisons. They raise an exception on failure, including under Python optimization. The two primary scripts share the routine for computing a maximum. The independent calculation uses a different representation of the constraints and a separate implementation of the endpoint sums.

### Four and six slots

[The first checker](software/many_check.py) computes the four-slot table in Section 7 and checks the fourteen regions for six slots. The variables in the six-slot check are the sums of the largest one through five entries of a sorted zero-sum vector. Intersecting five independent boundary planes gives a candidate vertex. The program tests all inequalities exactly and removes duplicate intersections. It also checks coverage of every unit box in the stated rectangle. There are 211 vertices counted across regions, giving 7,596 comparisons with pure profile pairs.

### The finite range of widths

[The second checker](software/fine_check.py) uses the first program's integer routine to reproduce both tables in Section 6. It tests $k=5$ and $7\le k\le35$. At a fixed endpoint $z=A/C$, the transformed profile values are scaled by $2Ck^2$. In opposite rank order, the error has zero mean. Only terms where the larger argument can switch need a correction. Interchanging the two profiles and negating the errors leaves the summed maximum unchanged. The first implementation therefore needs only one order of each pair.

Each entry in the following table gives first the largest upper bound divided by $h$, then the largest scaled excess $k(\text{upper bound}-23h/14+3/28)$. Maxima are taken separately. The label choices at a shared endpoint can differ.

| Interval | Left ratio | Left excess | Right ratio | Right excess |
|---|---:|---:|---:|---:|
| $[5/11,11/20]$ | $26195/15972$ | $3849/2156$ | $264911/161700$ | $5137/2940$ |
| $[11/20,3/5]$ | $880381/538560$ | $4558/3465$ | $4421/2700$ | $3343/3500$ |
| $[3/5,10/11]$ | $268287/164560$ | $821/1260$ | $6774/4165$ | $471/1540$ |

The second program also checks the rational quadratic inequalities for larger widths and the opposite-phase calculation at every width from 19 through 512. The proof for arbitrarily large widths is analytic.

### Independent checks

[The independent calculation](software/verify.py) includes every ordered pair of profiles. It sorts the differences and uses suffix sums to test all 2,379,504 triples of two profile indices and one error multiplicity, counted over the six endpoint tests and all their widths. It reevaluates each maximizing triple by direct rational substitution. A control calculation outside the specified width range gives $731/396$ at $k=3$, showing why the proof treats three slots separately.

[The region tests](software/regions.py), called by [verify.py](software/verify.py), use integer elimination in homogeneous coordinates. They check the five three-slot branches, the two four-slot rules and the six-slot table. The three-slot checks cover 107 vertices summed over branches and bands. The four-slot tests cover 27 vertices with the length parameter included. The six-slot check reproduces the 7,596 comparisons and coverage of 2,880 unit boxes. Further checks cover the signed seven-slot example, the profile at width 28, the separated field and the signs of all twelve entries in Figure 4.

### Why the common adjustment matters

[The translation test](software/translation.py) checks 6,720 rational examples of the three-row argument in Section 10. It first computes bounded targets from the limiting relation and then uses the actual relation for the smaller interval. In 5,916 examples dropping the common translation misses a per-slot bound. Its sum vanishes over all slots, but only some slots may use the smaller interval. A two-slot example in the paper exhibits the issue without a search.

These checks verify finite calculations and examples. The uniform asymptotic estimates and their dependence on the number of sites and slots rely on the proofs in the manuscript.

## Formal coverage

Three standalone Lean files cover finite parts of the argument.

* [Profiles](lean/Profiles.lean) gives the exact common-order maximum and witnesses, including the integer rank corrections.
* [Uniform](lean/Uniform.lean) bounds the change from rounding under the stated profile hypotheses.
* [Opposite](lean/Opposite.lean) proves the explicit family of lower witnesses against arbitrary transfers in the auxiliary problem.

There are 43, 10 and 29 checked statements respectively, counting auxiliary lemmas. These formal proofs do not establish the analytic comparison with a moving polynomial or the general sharp exponent for unrestricted roots.

With Lean 4.19.0 and [mathlib c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) on the import path, run

~~~sh
lean -j 1 lean/Profiles.lean
lean -j 1 lean/Uniform.lean
lean -j 1 lean/Opposite.lean
~~~

## Typesetting

Run pdfLaTeX three times on sites.tex from the top level of the archive. In a checkout, a matching installation can verify the source bundle and PDF with the following command.

~~~sh
python3 -BSO build.py --match
~~~

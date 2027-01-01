# What a random lattice cell costs

[Random cells](rays.pdf) · [Moving junctions](moving.pdf) · [Changing the lattice](integer.pdf) · [Numerical diagnostics](check.txt)

Normalize surface area by that of the ball of volume one. In large dimension $n$, the [unrestricted limit](../gaussian/gaussian.pdf) is $\sqrt 2$. What can one do at the next order?

## From random points to a periodic partition

Choose a lattice from the invariant probability law on lattices of covolume one. Its Voronoi cell consists of points closer to the origin than to other lattice sites. Follow a ray until it meets a wall. Finding that wall is equivalent to growing a ball tangent at the origin until the ball hits another site. Its volume becomes a random clock.

[The first paper](rays.pdf) uses [Klartag’s Poisson approximation](https://arxiv.org/pdf/2605.10479v1#page=3) on one and two such balls. A typical cell has area ratio exponentially close to

$$
a_n=\Gamma(2-1/n)
  \frac{\Gamma(n/2)\Gamma(n)}{\Gamma((n+1)/2)\Gamma(n-1/2)}
=\sqrt2\left(1-\frac{9/8-\gamma_{\rm E}}n+O(n^{-2})\right),
$$

where $\gamma_{\rm E}$ is Euler’s constant. The proof also treats all projection directions simultaneously. It gives a limiting minimax value of $\sqrt{2e}$ for the largest hyperplane projection of a volume-one convex lattice tile when the lattice may vary.

## Moving many junctions together

At a triple junction, three tensions in a plane pull on a common edge of the films. Typically their vector sum is nonzero. [The second paper](moving.pdf) constructs disjoint neighborhoods from the positions of the competing sites and moves each junction along its resultant force. The motion repeats by lattice translation. All cells remain translates of one bounded connected tile. Its volume is automatically one because the lattice has covolume one.

With probability tending to one, the saving in the area ratio is at least $0.05012/n$ for all sufficiently large dimensions. In particular the unrestricted infimum $K_n$ of the full area density and the area $b_n$ of the ball satisfy

$$
\liminf_{n\to\infty} n\left(1-\frac{K_n}{\sqrt2 b_n}\right)
\ge \frac98-\gamma_{\rm E}+
\frac1{12(1+\sqrt2\arctan\sqrt2)}.
$$

This gives a one-sided estimate on the correction. Its optimal value is unknown. The argument supplies no dimension-three improvement over Weaire–Phelan.

## What goes wrong on the integer grid?

[The third paper](integer.pdf) shows that every linear map carrying the original random lattice to the standard integer lattice sends its Voronoi cell to a body with area at least $\sqrt2\,n-O(\sqrt{n\log n})$, with exponentially high probability. This conclusion is specific to those linear images. The general fixed-lattice question differs from the Kelvin problem. See also [Abdul-Hadi’s fixed-lattice lower bound](https://github.com/nazeeh111/open-mathematics/blob/c04d02c95c2add2f19f938173260217531849aac/problems/19-integer-lattice-tiles/paper.tex).

## Replay

From the project root with NumPy available run

```sh
./run investigations/rays/check.py
```

The [script](check.py) checks the curved displacement energy by quadrature and tests 800 surface Jacobians using Gram determinants. It samples 40,000 rays per dimension from the comparison Poisson process by generating just the coordinates needed in the span of the first three sites. The recorded area estimates are sample averages. The standard error refers to the lower estimate of the scaled gain. The two gain columns count observations still unresolved after 256 additional points as zero and as unobstructed, respectively. These columns expose a sampling cutoff and are subject to Monte Carlo error. The transfer to Haar random lattices and all asymptotic statements rely on the analytic proofs.

[Source for random cells](rays.tex) · [Source for deformations](moving.tex) · [Source for integer coordinates](integer.tex)

# How many bodies can rotate together?

Suppose the masses are listed from heaviest to lightest. The leading two may have **any** ratio. From the third body onward, make each mass sufficiently small compared with its predecessor. If the ratio of the longest to shortest distance is bounded at one instant, the [proposed theorem](../../paper/hierarchy.pdf) says that exact constancy of the scalar moment of inertia forces a rigid rotation.

![Two Newtonian relative equilibria at the same angular speed with seven and five bodies](../../visualization/rotations.gif)

**Seven bodies can fit with a leading pair. Five can fit with a single dominant mass.** The diagrams show two genuine positive-mass examples. Each frame uses the centers of certified boxes. The markers distinguish the largest masses in each system. The lines are visual guides. [Check both boxes](sites.md) · [Reproduce the animation](../../visualization/README.md)

## Exact scope

Fix $N\ge3$ and $A\ge1$. There is a number $\delta>0$ depending on $N,A$ such that for the Newtonian problem in space,
$$
 m_1\ge m_2\ge\cdots\ge m_N>0,\qquad
 \max_{2\le j<N}\frac{m_{j+1}}{m_j}<\delta,\qquad
 \frac{\max r_{ij}}{\min r_{ij}}\le A
$$
at one instant of a collision-free constant-inertia motion imply relative equilibrium and $N\le7$. If also $m_2/m_1<\delta$, then $N\le5$. In particular one cannot evade the count by letting the first two masses drift farther apart in size.

The threshold is qualitative. The two examples prove that the counts are sharp in these limiting regimes. Their mass ratios do not supply a threshold for other motions. The unrestricted conjecture remains open here. Two comparable lighter bodies, a collapse of length scales as the mass ratios shrink, or several large bodies far from the configurations below can require different arguments.

## The two mechanisms

**A leading pair.** A circular binary has five equilibrium sites in its rotating frame. To force a lighter body to occupy one, the proof first shows that the body's measured energy has only finitely many time frequencies, possibly with polynomial factors. It then studies complex zeros of its distances. A second use of the same idea rules out residual motion at positive masses.

**A single dominant mass.** Independent Kepler circles might seem to offer unlimited room. The first changing separation creates a complex singularity in a coefficient of inertia. A new Kepler orbit at the very same order cannot cancel it. Once all satellites are on a common limiting circle, slow angular motion sees just three stationary offsets from the first satellite, $60^\circ$, $180^\circ$ and $300^\circ$. Excluding motion on that slower time scale is essential.

| Read the argument | What has to be proved |
| --- | --- |
| [Velocity control](../rate.md) and [the fastest pair](../pair-frequency.md) | A body with very little mass cannot pass arbitrarily fast relative to the gravitational time scale. |
| [Observations on short intervals](../observation-bound.md) | Rapid passage leaves a lower bound on the error of any polynomial fit of fixed degree. |
| [Planar motion](restricted-plane.md) and [a spatial particle](collinear-centers.md) | For a spatial particle attracted to collinear rotating centers, the spherical observable cannot be an exponential polynomial unless the particle is stationary in the rotating frame. |
| [Two leading masses](hierarchy.md) | Use the spatial result twice, including for a formal complex series. |
| [One dominant mass](one-dominant.md) | Deal with the extra Kepler orbit and the slow angular equation. This removes the bound on the leading mass ratio. |
| [Sharpness](sites.md) | Continue every assignment of distinct limiting sites to strictly positive masses. Certify two examples by interval arithmetic. |
| [A collinear rotation](../collinear-local.md) and [several leading masses](several-leading.md) | A spectral test gives local rigidity for generic leading masses. With $k$ such primaries there are $k+3$ sites for lighter bodies. |
| [Second proof for a binary](two-centers.md) | A candidate frequency forces another frequency whose conjugate coefficient is missing. |

## Replay

From this directory run the first two commands with standard Python. The last command also needs SymPy.

~~~sh
python3 -B sites.py --search
python3 -B ../check_collinear.py
python3 -B check_restricted.py
~~~

[The Lean file](../../lean/Saari/Restricted.lean) proves eight algebraic implications used in the spatial calculations, conditional on the displayed leading equations. The complete arguments about differential equations, algebraic curves, weights and time scales are mathematical proposals for independent review.

[46-page paper](../../paper/hierarchy.pdf) · [LaTeX](../../paper/hierarchy.tex) · [Standalone source and checks](../../paper/hierarchy-source.zip) · [Back to Saari’s conjecture](../../README.md)

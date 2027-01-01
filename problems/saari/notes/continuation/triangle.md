# A triangle that passes three derivative tests

[Watch the certified motion](../../visualization/three.gif) · [Exact calculation](check_four.py) · [Interval proof](../../visualization/three.py) · [Frame data](../../visualization/three.json)

The general [four derivative criterion](shape-turns.md) is sharp without a hypothesis on scalar inertia. At time zero the positions and velocities in one inertial frame, before centering, are
$$
 \begin{array}{c|c|c|c}
 i & m_i & q_i & v_i \\ \hline
 1&94068/13849&(0,0,0)&(0,0,0)\\
 2&16464/13849&(2,0,0)&(0,0,2)\\
 3&32928/13849&(-9/4,\sqrt{495}/4,0)&(0,0,-1)
 \end{array}
$$
Use $G=1$. These three bodies always form a triangle or lie on a line. Their plane is free to move. In this example it starts to tilt immediately. The center of mass is at rest.

## Exact derivatives at zero

The initial side lengths in the order $12,13,23$ are $2,6,7$. Reflection in the original plane reverses the velocities and fixes the positions. Thus each squared distance $s_{ij}$ is even in time. The initial position differences paired with the corresponding acceleration differences give $-4,-1,-9$, canceling the squared relative speeds. All three first, second and third derivatives vanish on every squared distance. The fourth derivatives are
$$
     -\frac{2024380}{52307673},\qquad
     \frac{24029550}{17435891},\qquad
     -\frac{135366465}{17435891}.
$$
For the barycentric scalar inertia there is a longer delay. With ordinary Taylor coefficients,
$$
 I(t)-I(0)=\frac{190904895935}{53505811913643056}\, t^8 + O(t^{10}).
$$
Thus the motion is not a counterexample. All of these identities use rational arithmetic in the coordinates $(x,\sqrt{495}\,y,z)$. The coefficients for the potential follow by expanding $s^{-1/2}$ using $2(s^{-1/2})'=-s's^{-3/2}$. The inverse cube follows by dividing by $s$. Pair forces give each next position coefficient. Twice kinetic energy initially equals the positive potential. Energy conservation gives $I''=2(U-U(0))$ at all times, so the first potential change, at order six, is divided by 28 to give the first inertia change.

As a separate check of the planar instant calculation, keep the same positions, use the masses in the second case of [check_four.py](check_four.py), and add a planar rotation of rate $\sqrt{495}/100$ to the displayed velocities. Here again $Q'=Q''=0$. In the notation of the shape proof $B=Q^{(3)}\ne0$ and $Q^{(4)}=cB$. Exact expansion gives
$$
 \begin{aligned}
 \operatorname{tr}(A Q^{(6)})-c\operatorname{tr}(A Q^{(5)})
      &=-\operatorname{tr}(H B),\\
 2U^{(6)}+\operatorname{tr}(A Q^{(6)})&=-10\operatorname{tr}(H B).
 \end{aligned}
$$
This tests the coefficients before imposing constant inertia. The same program checks all four Gram derivative identities in 20 examples using the full Cartesian equations.

## Between the displayed frames

The program [three.py](../../visualization/three.py) verifies 80 steps of length $1/20$ with outward integer intervals on a grid of spacing $10^{-90}$. It uses the Cartesian series recurrence in [check.py](../../checks/jets/check.py) on all three pairs, with ordinary orthonormal axes. The initial square root is enclosed by integer square roots.

At each step, for $0\le h\le1/20$ enclose each position coordinate by its initial affine motion plus the interval of radius $2(1/20)^2$. The force on this tube has each acceleration component strictly smaller than 4 in absolute value, and every distance is greater than one. A first exit would contradict the integrated acceleration bound. The tube also bounds the change in each velocity by integrating its force intervals.

The point series gives position coefficients through degree 26 and velocity coefficients through degree 26. Taylor's theorem encloses their remainders by the degree 27 coefficients evaluated on the whole tube of positions and velocities, times $(1/20)^{27}$. These are obtained from a position expansion through degree 28. All lower terms are evaluated at the start of the step.

The same calculation uses potential and $s_{23}'/2$ through degree 25 with the degree 26 coefficient on the whole tube for the remainder. At the initial step we discard the lower terms known to be exactly zero, bounding $(U(t)-U(0))/t^6$ and $s_{23}'(t)/(2t^3)$ by interval evaluation. At every other step we bound the undivided expressions. The first is strictly positive and the second strictly negative throughout each positive-time step. Since $I'(0)=0$, inertia increases strictly and side $23$ shortens strictly for $0<t\le4$.

At time 4 the side length is between 4.9867 and 4.9868. The gain in inertia is between 0.15469 and 0.15470 from an initial value near 72.61412. The 81 samples give centered Cartesian positions, velocities and lengths with absolute rounding error at most $10^{-12}$ and the nonzero gains with relative error at most $10^{-8}$. Projection can foreshorten the triangle. The plotted lengths use all three coordinates.

## Replay

From the Saari project directory run the following commands with assertions enabled.

~~~sh
python3 -B notes/continuation/check_four.py
python3 -B visualization/three.py
python3 -B visualization/render_three.py --check
~~~

The first two use only the Python standard library. The renderer uses Pillow and the fonts provided by Matplotlib. The stored samples are equally spaced in physical time. The first and last frames are held for viewing.

# A test for branching on a square net

Allow arbitrarily large factors whose sites can wind around a torus, bend, form loops and coexist in any orientation. Draw all nearest-neighbor edges with both ends in the same factor. Can every vertex in that graph have degree at most two?

For a product of states on disjoint factors, assign its sites the colors of those factors. A **junction** is a site with three or four neighbors of its own color. This definition counts the induced subgraph on the sites of a factor. It makes no claim that there are Bell pairs on its edges or that the state has a particular circuit representation.

Take a spin-half square lattice with even periods of at least four, no duplicate edges, and test energy $u=\sum_{\langle ij\rangle}\mathbf S_i\cdot\mathbf S_j/N$ in expectation, with $N$ spins and each edge counted once. It is also possible to sum this observable over layers. The partition may connect sites on different layers. Let $c$ bound from below

$$
\min_{0\le x\le1/2}\left[
  \frac14 E_0\left(\sum_{i=1}^4\mathbf S_i\cdot\mathbf S_{i+1}
      -2x\sum_{i=1}^4(-1)^i S_i^z\right)+x^2\right]
$$

on a periodic four-site ring. Our comparison gives $c=-0.58408$. Given $u\le U<c$, the following bounds hold in **every** pure product ensemble, with arbitrary factors and mixtures. Frequencies are averaged over sites and ensemble components.

- At least $2(c-U)/3$ of sites are junctions.
- At least $(c-U)/(c+3/4)$ of sites belong to same-color connected components containing a junction.

## Proof

Replace each edge across colors by $-(|m_i|^2+|m_j|^2)/2$ where $m_i=\langle\mathbf S_i\rangle$. The original expectation is at least this large. In a same-color component of degrees $d_i$ this gives its internal exchange minus $\sum_i(4-d_i)|m_i|^2/2$.

A cycle in a component of maximum degree two has even length at least four. Its cost is the exchange minus $\sum|m_i|^2$. Complete the square with fields $-2m_i\cdot\mathbf S_i$ and constants $|m_i|^2$. Apply the [column inequality](geometry.md) with period four. This gives at least $c$ per site. For a path, repeat copies alternately in the original order and the reversed time-reversed order. In the product of copies every artificial interface realizes exactly the additional end cost, half the negative squared mean on either side. Take enough copies that the periodic chain has even length at least four. This also covers isolated sites. Distinct components need not have independent states because only their separate marginal costs enter.

For unrestricted components, at a site of degree $d$ the operator $\mathbf S_i\cdot\sum_{j\sim i}\mathbf S_j$ is bounded below by $-(d+2)/4$. Couple the central half spin to neighbor spin at most $d/2$ to see this. Sum and divide by two. Since $|m_i|\le1/2$, the missing edge charge is at worst $-(4-d)/8$ per site, giving $-3/4$ per site in total. This proves the second bound by averaging the two kinds of components.

For the first bound, delete internal edges until every degree is at most two. At each step pick a vertex of degree at least three and delete one incident edge. This takes at most twice the original number of junctions. Pay $3/4$ for each deleted edge since its energy is at least $-3/4$ and assigning the two new end penalties can only lower the comparison. The remaining paths and cycles obey the previous bound. Thus $u\ge c-3p/2$ for junction density $p$. Linearity permits arbitrary changes of partition between terms. Separately the fraction of entangled nearest-neighbor **reduced pairs** on the physical lattice is at least $\max(0,-U-1/2)$ by the singlet projector. The marginal and factor statements are logically distinct.

## Model application

The CFTD hypothesis is a nearest-neighbor spin-half square lattice with exchange $J$. Use both periods divisible by eight for the trial tiling or take the thermodynamic limit. An integer search produces a state on an open $4\times4$ cell in the zero magnetization sector. The sign of each amplitude is reversed for odd sublattice up-spin parity. All transverse means vanish. Reflect the cell at each boundary, applying spin time reversal each time. The tiling is consistent in both directions. Each outside neighbor of a boundary site has exactly the opposite mean. With $d_i$ now its degree *inside the cell*, the trial expectation per site is

$$
t=\frac{\langle H_{\rm cell}\rangle-\frac12\sum_i(4-d_i)|m_i|^2}{16}\le-0.62436.
$$

The search field does not appear in the test energy. Both the normalization and the bond terms are evaluated with integer arithmetic. The [column trace inequality](geometry.md) first reduces the horizontal period to four, then the vertical period to four, bounding the log partition function per spin above and the ground energy per spin below. The [numerical checker](numerics.md) uses half shifts and reflections independently in the two coordinates of this torus. The entropy and DM comparison follow [the ladder argument](thermal.md) with a square-lattice XY bound in place of the one-dimensional bound. For each star the transverse exchange has blocks with off-diagonal magnitude $\sqrt{s(s+1)-m(m+1)}/2$ where the four neighbors have collective spin $s\le2$ and integral $m$. Thus the star costs at least $-\sqrt{6}/2$ and the XY energy per spin at least $-\sqrt{6}/4>-0.613$ after counting each bond twice. The corresponding DM numerator term is $0.613 z d^2/2$. The DM extension requires a common axis and bounded coefficients on each plane. This assumption is optional. The additional interactions reported in real CFTD are the reason the ideal calculation has a separate label.

Earlier energy tests on the square lattice bound the number of spins in a factor, for example [Gühne and Tóth](https://arxiv.org/abs/quant-ph/0510186). Here the excluded class includes some factors as large as the system permits under the degree constraint.

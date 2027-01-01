# Changing the layer assignments and the relative rotation

These two searches release the site rules of the regular crossing.
Both allow the winning site on an original cube boundary to change.

## Exchange the heights on individual tiles

In the smallest [crossing](crossing.md), independently exchange the two
principal heights, zero and one half, on each of the six planar tiles.
The vertex columns at one quarter and three quarters stay in place.
Where neighboring tiles disagree on the height of their common edge
midpoint, remove that midpoint. Rescale the transverse dimensions to
preserve unit mean volume with axial period two.

[The search](perturb.py) maps the six polygons by the isometries of
their periodic square and permits a common exchange of all heights.
This groups the 64 assignments by their geometric symmetries.
The unmodified crossing and its common height exchange are the control.
The remaining choices can create closed boundaries around several
tiles. They need not preserve the coordination counts of the original
diagram.

## Rotate the dense planes

In an A15 orientation one can take a dense plane to be the lattice
$2\mathbb Z^2$ decorated at $(0,1),(1,1/2),(1,-1/2)$. Its sparse
neighboring plane has a single site at the origin of each such square.
In A15 the next dense plane is turned through a right angle.

[The rotation search](twist.py) instead uses row-vector rotations
$$
 R=\frac15\begin{pmatrix}3&4\\-4&3\end{pmatrix},\qquad
 RQ,\quad Q=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$
Both orientations share the square periods $(4,2),(-2,4)$ with the
first plane. This square has area 20, so each dense plane contains
15 sites and has five nominal sparse sites. Translate the second plane
by $(j,k)/20$ in the common period basis, using
$(j,k)=(0,0),(1,0),(2,0),(0,2),(2,2),(1,1)$.

Match the two sets of five sparse sites at minimum summed squared
periodic distance. The midpoints of these pairs give the two sparse
planes between successive dense planes. Also try using a different
matching in the second gap, removing the midpoint of the most widely
separated pair in one or both gaps, and adding an interstitial in the
second gap. The interstitial proposal maximizes nearest-site distance
on a $48\times48$ transverse grid. These are 60 starts with 38 to 41
sites, not an enumeration of grain boundaries.

## Comparing the starts

Both searches take six equal-volume Lloyd steps. At a step each site
moves to the centroid of its power cell after solving for the weights.
The solver computes volumes and centroids by tetrahedra from the site
to a convex hull. The derivative of volume with respect to weight
differences has one conductance per face, its area divided by twice
the distance between the two sites. The index of a site fixes a
weight gauge. The final weights enforce mean and individual volumes
before measuring area.

Lloyd iteration is a geometric initialization. It does not minimize
surface area, and a screen value is not the area of a relaxed film.
The [classification](classify.py) rebuilds each power diagram and
reports whether precisely three supporting planes meet at each vertex.
Short edges and nonsimple vertices can obstruct a direct film solve.

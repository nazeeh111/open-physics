# A changing tetrahedron with nearly constant inertia

![Centered motion and the two measured observables](tetrahedron.gif)

Download the [standalone viewer](index.html) and open the saved HTML file
in a browser, or play the [silent film](four-bodies.mp4). The viewer
contains all its data and works offline.
The viewer lets you vary the camera, time and selected edge, then compare
the motion with an exact rotating square. The square uses four unit masses,
unit radius and angular speed squared $1/\sqrt2+1/4$ at $G=1$.
It has different physical data from the tetrahedron. The masses determine
the center and the accelerations. Marker radii are for visibility.

The first system is the increasing root in [the initial-state certificate](../checks/jets/finite-jets.md).
Its first 19 derivatives of centered inertia vanish at zero. Its distance
between bodies 1 and 3 decreases from 3.36474255 to 2.95861400 while
the inertia grows by only about $1.12209\times10^{-9}$ from 93.07980098.
Every displayed position and velocity is relative to the moving center of
mass. The film holds its endpoints. Underlying samples are equally spaced
in physical time at $1/40$, with $0\le t\le2$. An orthographic projection
of three-dimensional data can hide depth and foreshorten an edge. The
numerical edge lengths use all three dimensions.

## What is checked

[trajectory.py](trajectory.py) starts from an interval containing a unique
root and integrates 80 validated Taylor steps. It proves a strict increase
of inertia for every positive time through 2. In each stored frame the
conversion to floating point is checked to absolute error at most $10^{-13}$
for each coordinate, velocity, mass and initial inertia, and relative error
at most $10^{-8}$ for nonzero changes in inertia. The drift is stored
separately. Subtracting two displayed rounded inertias would lose the signal.
[An independent dyadic calculation](../checks/jets/crosscheck.py) uses
different time steps, the third derivative and Bernstein polynomials.
It also proves strict shortening of edge 13 and nonzero oriented volume
on the full interval. The slider selects the nearest stored frame. Pixel locations
are illustrative. The mathematical enclosures apply to the actual trajectory.

~~~sh
python3 -B trajectory.py
python3 -B ../checks/jets/crosscheck.py
python3 -B check_dynamics.py
python3 -B preview.py --check
python3 -B film.py --frame 40 --out middle.png
python3 -B film.py --out replay.mp4
~~~

The first command checks that the template and certified data reproduce
the delivered viewer byte for byte. Add `--write` to regenerate it.
Only the standard library is needed for the first two commands. The
floating-point comparison uses NumPy and SciPy's DOP853. Movie rendering
uses Pillow, Matplotlib's bundled fonts and FFmpeg with libx264. Video is
1280 by 720 at 10 frames per second, 121 frames including endpoint holds.

[The GitHub preview](preview.py) renders every other verified sample.
It uses the same camera and three-dimensional coordinates as the film.
The preview holds the two endpoints and repeats. The check decodes all
41 GIF frames and compares each pixel and duration with a fresh render.
Exact image comparison requires the same Pillow rasterizer and fonts.

## Two rotations with exactly constant inertia

![A seven-body and a five-body relative equilibrium at unit angular speed](rotations.gif)

These examples show the two sharp body counts in the [ordered-mass paper](../paper/hierarchy.pdf). They are different from the tetrahedron above. In both cases the positions rotate rigidly. The perspective is perpendicular to the plane, with one length scale for both panels. A counterclockwise revolution takes $2\pi$ time units and plays over eight seconds. Green marks the two equal largest masses on the left and the single dominant mass on the right. Orange marks the other bodies. Symbol sizes distinguish these groups. The segments are visual guides.

The [interval certificates](../notes/restricted/sites.md) prove exact equilibria within $10^{-31}$ in each listed coordinate before centering. [rotations.py](rotations.py) checks both certificates, subtracts the mass-weighted center, and applies the analytic rotation to those approximate positions. It independently checks all pair distances, acceleration components and the virial identity in floating point, including the row omitted in the interval proof. The last step compares every pixel and duration of all 80 GIF frames with a fresh rendering using Pillow and the Matplotlib fonts.

~~~sh
python3 -B ../notes/restricted/sites.py --search
python3 -B rotations.py --check
~~~

## Three bodies and a tilting plane

[![The 2–3 side starts at 7 and shortens to 4.987 while inertia increases by less than 0.22 percent.](three.gif)](../notes/continuation/triangle.md)

All three squared distances start with exactly zero derivatives of orders one through three. The side in orange changes at order four. The inertia changes at order eight. The [proof and initial conditions](../notes/continuation/triangle.md) show why these delays differ. This is a sharp example for the [four derivative theorem](../lean/Saari/DistanceDerivatives.lean) that uses every pair.

The fixed orthographic projection shows a plane tilting in three-dimensional space. A plus sign marks the center of mass and trails show recent motion. Marker sizes distinguish the masses. The side length uses all three coordinates. The graphs have different vertical scales and share the time axis. The 81 samples are separated by 0.05 time units. The endpoints pause for viewing.

~~~sh
python3 -B ../notes/continuation/check_four.py
python3 -B three.py
python3 -B render_three.py --check
~~~

[three.py](three.py) proves strict shortening of side 2–3 and strict increase in inertia over the whole positive-time interval through 4. It verifies [the numerical samples](three.json) against integer intervals. [render_three.py](render_three.py) verifies the camera, center of mass, physical invariants and chart values before comparing each rendered frame and duration. To regenerate, use `python3 -B three.py --write` and then `python3 -B render_three.py`.

## Predicting the fourth body

[![Six masses and a ring predicting one position from three others](six.gif)](../notes/affine/six.md)

All six dots represent gravitating point masses. The ring predicts body 4 from the initial affine relation involving bodies 1, 2 and 3. It has no mass. The error and the relative change in inertia are computed in three dimensions. The left view uses a fixed orthographic projection, with tails joining previous samples.

Run these checks from `problems/saari`. The [first](six.py) uses integer interval arithmetic and the standard library. The [second](render_six.py) needs Pillow and Matplotlib. It retests the camera, energy, angular momentum, center, prediction and measurements before comparing all frames in RGB and all durations. The original rendering uses the bundled DejaVu and STIX fonts. Different rendering environments can affect exact raster comparison.

~~~sh
python3 -B visualization/six.py
python3 -B visualization/render_six.py --check
~~~

The [66 samples](six.json) run from 0 through 6.5 in steps of 0.1. One step is displayed every 100 milliseconds, with longer pauses at each endpoint. To regenerate the files use `six.py --write` and then `render_six.py` in this directory. The [proof of the initial derivative orders](../notes/affine/six.md) uses the exact equations for the masses and the rotation vector.

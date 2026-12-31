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

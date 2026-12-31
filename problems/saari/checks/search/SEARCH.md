# Four-body derivative search, 29 December 2026

The [rigorous checks](../jets/README.md) use two stored boxes and two families. This directory records how
the approximate starting points were found. No search status or floating
point output is used as a proof.

The scratch programs use C++17, forward derivatives, row-scaled damped
Newton steps and randomized starts. The C++ random distribution and
floating point optimizer may vary across standard libraries. Validating
the stored roots uses Python integer arithmetic independently of this.
From this directory the search commands were

```sh
clang++ -O3 -ffast-math -std=c++17 hunt.cpp -o hunt
./hunt 1000 9 1 100
./hunt 12000 9 731 180
clang++ -O3 -ffast-math -std=c++17 plane.cpp -o plane
./plane 4000 10 151 160
clang++ -O3 -ffast-math -std=c++17 line.cpp -o line
./line 3500 10 193 260
clang++ -O3 -ffast-math -std=c++17 epsilon.cpp -o epsilon
./epsilon 6000 7 3737 180
```

The one-pair reflection search reached order 19. The first output lines
of `run1.txt` and `run9.txt` give the increasing and decreasing starting
points respectively. The planar normal-velocity runs, including a
near-collinear initialization, gave no accepted 10-equation steps in
those two finite scans. This is not an exclusion. A separate lower-order
run `./plane 1000 7 223 160` gave two trial points in `plane7.txt`.

The last C++ program evaluates the first variation about a circular
binary at zero light mass, eliminating the virial equation for the
velocity correction. The first line in `epsilon7.txt` gives the starting
point for the two equal heavy masses. Continuation breaks the reflection
by fixing the third body's height to 0.03 and allowing the second heavy
mass to vary. The proof reverses which of these two variables is fixed,
so it works for an open interval of external mass ratios.

```sh
python3 -B proto.py run1.txt 0
python3 -B proto.py run9.txt 0
python3 -B refine_eps.py 0
python3 -B broken.py .03
```

The limiting angle calculation and subsequent rigidity argument are in
[the mathematical notes](../jets/limiting-angles.md).

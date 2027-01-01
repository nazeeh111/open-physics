# Cubic flux across a wall

[Paper](cubic.pdf) · [Source](cubic.tex) · [Lean](../../formal/Wall.lean)

This proof gives a full perimeter density greater than **4.933** in three dimensions. The [Gaussian method](../gaussian/README.md) gives a stronger overall estimate.

```sh
python3 -B investigations/cubic/wall.py
python3 -B investigations/cubic/verify.py
python3 -B investigations/cubic/crosscheck.py
```

Compare [wall.txt](wall.txt), [verify.txt](verify.txt) and [crosscheck.txt](crosscheck.txt). The first checks seven principal minors. The second encloses the local inequalities on 32,052 leaves and evaluates the final margin. The third uses a different subdivision into 29,701 leaves with rational arithmetic and enclosed square roots. Two controls detect a draft error in the rounding direction for a subtracted square. Both repaired computations have positive margins.

[Wall.lean](../../formal/Wall.lean) proves the sharp condition $45c\ge 50+4\sqrt{10}$ in coordinates adapted to the wall, with counterexamples below the threshold. The choice of frame, transport and geometric reduction are outside this formal proof.

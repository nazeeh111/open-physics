# Complete orbits and complex time

[Recurrence and auxiliary functions](recurrence.md) shows why it suffices
to rule out recurrent nonrigid trajectories on a fixed positive-deficit
level. It also gives a polynomial observable once a positive lower bound
on a finite sum of derivative squares has been proved. The comparison
oscillator in the same note illustrates the limitation of bounding the
spectrum without using the inverse-cube edge law.

[The elementary tests](elementary.md) include a separate derivation of
the shell estimate and a conditional rigidity theorem when every squared
distance extends to an entire function of finite exponential type.

For four bodies the following arguments assume single-valued continuation
in **complex time**. Real collision exclusion by itself gives no such
extension. In order of increasing scope, read the proofs for
[entire positions](entire.md), [meromorphic positions](hidden-poles.md)
and [isolated singularities](isolated.md). The final fixed-distance
argument in the first file applies to every finite body count without
any complex-time hypothesis. [The algebraic boundary arguments](../geometry/README.md)
instead work on varieties of initial data and do not assume that evolution
in physical time reaches every point.

~~~sh
python3 -B check_shell.py
python3 -B check_hill.py
python3 -B check_identities.py
~~~

These are exact intermediate arithmetic checks. None tests a proposed
unrestricted solution by integrating it for an infinite time.

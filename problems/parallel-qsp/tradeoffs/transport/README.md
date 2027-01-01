# Real polynomials from complex zeros and the sharp loss in the uniform norm

[Article](transport.pdf) · [LaTeX source and checks](arxiv/transport.tar.gz)

A prescribed split of a polynomial may be expensive when its two factors are large at different points on $[-1,1]$. One way to study the cost is to replace every nonreal zero by a random real zero with the same log distance on average.

A single phase permits all replacements at once. The full product pays at most $\log 2$ in expected log norm, with a sharp degree-dependent correction. The article determines that correction to relative error $O(1/n)$.

For a fixed split, the log cost of the original is at most $\log 2$ plus the expected log cost of its real replacements. This constant is sharp even for two equal blocks. Each replacement must respect specified probabilities for the real roots joining a given block. Choosing each real split optimally can violate the constraints.

The sharp exponent for optimizing an arbitrary complex list remains open. The random family is used to compare polynomials. It does not implement the original response on quantum hardware.

## Two checks on concrete instances

Use Python 3.10 or newer and the standard library. The following commands work from this directory in a checkout or from the extracted archive's `anc/` directory.

```sh
python3 -BSO software/arc.py
python3 -BSO software/projections.py --verify cases/band-report.json
python3 -BSO software/projections.py --power 1
python3 -BSO software/check.py
```

* In [arc.py](software/arc.py) the degree-20 original has cost one for every assignment. A rational real replacement has two outlying roots. A split keeping both costs about 2.1182, but every split separating them costs more than 103. The prescribed probabilities force separation at least 26.31 percent of the time at that phase. The [report](cases/arc-report.json) uses rational brackets for all twenty real roots and the full interval norms. The separate asymptotic argument in the article gives a lower bound on a whole phase interval.
* [projections.py](software/projections.py) compares all 35 balanced splits in the [eight-label input](cases/band.json) from the companion paper on roots at different heights. Both direct squared moduli and two real projections at power eight certify the winning block 1, 4, 5, 8. The direct check uses fewer terminal intervals and gives the tighter enclosure. At power one the projected bounds overlap. The [report](cases/band-report.json) is verified by recomputing every comparison.
* [check.py](software/check.py) performs 768 exact projection evaluations, 441 Legendre inner products, 2,040 checks of the degree-dependent inequalities, a certificate replay and eight negative controls. All tests remain active with Python optimization enabled. The asymptotic proofs are analytic.

## Other small inputs

```sh
python3 -BSO software/projections.py cases/band.json --power 8
```

The input fields are k equal to two, a positive integer q, and sites. Each site is a list of its real part, imaginary part and positive integer count. For a real site, the imaginary part may be omitted. Coordinates must be integers or quoted rational numbers. The total count must be twice q. Rows are expanded in order, with labels numbered from one.

The script encloses the cost at the best upper bound and reports whether every competitor has a strictly larger lower bound on the numerator. An unresolved comparison is not a certificate of a tie. The test enumerates every balanced split up to complement and is intended for small inputs. A subdivision limit raises an exception if the requested enclosure is not reached.

## Rebuild

Compile transport.tex with pdfLaTeX three times with shell escape disabled. The figure uses TikZ. In a checkout the following commands build and verify the archive and PDF.

```sh
python3 -BSO build.py --write
python3 -BSO build.py --match
```

The byte comparison requires matching TeX versions and fonts. No network calls or external plotting program are needed to run the checks.

# Common lifts of Pauli observables and optimal fidelity on three qubits

Open Physics · Research draft · 1 January 2027

[Paper](main.pdf) · [LaTeX source](main.tex) · [Rational certificates](check.py) · [136 and 137 sites](boundary.py) · [Direct vector checks](vectors.py)

At total nonidentity Pauli error probability **4873/20000**, the largest entanglement fidelity for sending half of a Bell pair through **three** uses is **15127/20000**. Sending the logical qubit through a single site attains it. Every optimal code does this up to the site and choice of basis, with a fixed state on the other sites.

The result allows arbitrary fixed encoders and decoders, without feedback or shared resources. With shared classical randomness the same optimum follows by conditioning on the seed. It does not decide whether arbitrarily long codes have positive unassisted quantum capacity.

## What is compared

The Bloch multiplier is `t = 1 − 4q/3`. A common lift is one linear map from a specified space of receiver observables to the environment. It preserves every mean and never increases the second moment of a Hermitian observable, for every input. The map can depend on the block length.

| Test | Result |
| --- | --- |
| Every observable on one, two or three sites | Sharp endpoint at the positive root `t°` of `t³ + 3t² − t − 1 = 0`, approximately 0.675130870566646 |
| Entanglement fidelity on up to three sites | Optimum `(1 + 3t)/4` throughout `t° − 0.000003 ≤ t ≤ t° + 0.000003`. The interval is sufficient. Its width is not claimed sharp. |
| Every sum of one- and two-site terms at each length | Sharp threshold between 0.67480710197962 and 0.67480710197964, allowing overlapping pairs |
| The same degree-two test at `t°` | A common lift exists exactly through **136 sites**. On 137 sites, three tests already conflict. |
| Successive binary measurements on fresh groups of at most three sites, with classical memory | At `t ≤ t°`, this restriction on one decoded logical basis forces fidelity at most 0.758076 at any length |
| A stronger comparison of both multiplication orders on a general Pauli channel | A semidefinite test using a distribution on eight sign triples. For exactly three positive error probabilities it is equivalent to antidegradability. |

The fidelity proof first controls a code's loss at the cubic endpoint, then bounds how much higher-weight terms can change its performance nearby. This transfer reaches `t = 10127/15000`, which lies just above the point where even a single-site common lift fails.

## Relation to earlier work

The single-site cutoff and the use of environmental estimators are established ingredients. Aharodni's [measurement paper](https://aixiv.online/abs/2612.13249v1) gives the fidelity inequality for one logical basis and a stronger block comparison covering arbitrary measurements. His [common-lift paper](https://aixiv.online/abs/2612.13251v1) handles arbitrary lengths with a product-basis diagonal input in the Fisher comparison and studies families with high-degree postprocessing. The three-site result here allows all input states. The degree-two theorem asks about one common map on the whole linear span at each length. Failure of such a map does not exhibit an observable violating a capacity test. The paper gives the full comparisons and references.

## Reproduce the checks

Run these commands in this directory with Python 3.10 or later. All three scripts use only the standard library.

```sh
python3 -I -B check.py
python3 -I -B boundary.py
python3 -I -B vectors.py
```

The first command verifies the seven classes of ordered commuting pairs, all finite scalar bounds in the fidelity argument, the degree-two crossing, the sparse construction, the length-175 obstruction and the Pauli examples. It uses exact fractions, rational intervals rounded outward, and integer square roots. The input weights in Table 1 are explicit. No optimizer or stored search results are required.

The second command verifies the sharp finite transition. At 136 sites the estimator may also depend on the error labels outside a pair. The upper bound at 137 sites uses just a single pair, a sum over disjoint singlets and a sum over all pairs on a product input. Their required inequalities would give a nonpositive value for a strictly positive quadratic form.

The third command explicitly applies the Stinespring isometry to complex input vectors. It checks the two moments for the three-site and degree-two constructions and evaluates all 64 error branches for three-site transmission on five codes at four multipliers. These floating-point checks test the implementation. The proofs of the uniform claims are in the paper.

## Rebuild the PDF

Use pdfLaTeX with the AMS classes, Latin Modern, geometry, booktabs, microtype, TikZ, hyperref and bookmark. The figures are drawn in the source. For a POSIX shell, build in a fresh directory.

```sh
build=$(mktemp -d)
export SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -file-line-error \
    -interaction=nonstopmode -output-directory="$build" main.tex || exit 1
done
printf '%s\n' "$build/main.pdf"
```

The bundled PDF was built with TeX Live 2026. Fonts and package versions can affect the exact PDF bytes.

# A bound from conditional absolute values

The manuscript proves $v_c<0.6923157$ and $K_{\mathrm G}(3)>1.44442773$ using [Pokutta's dyadic rotations](https://lemmata.iol.berlin/grothendieck-lower-bounds/dyadic-rotations/) and [the modified cap, Proposition 4.1](https://github.com/nazeeh111/open-physics/tree/809c343ce025b20558e13cd2f88f86102c25795f/problems/werner-projective). The finite examples give violations at $0.692316$ and $0.692317$. These bounds leave the single-copy projective question at $173/250$ open.

## Verify

Use Python 3.11 or later and the standard library in this directory or in the extracted `anc` folder.

```sh
python3 -ESBu verify.py
```

This runs offline. It pins the JSON data by SHA-256, checks the constants and the two finite comparisons, runs two angular proofs over 4,096 closed bands and tests matrix entries. Use `shasum -a 256 -c SHA256SUMS` to verify the file set. The optional parts below let you run the angular proofs separately. The final part checks the scalar and entry calculations alone.

```sh
python3 -ESBu verify.py --part legendre
python3 -ESBu verify.py --part cosine
python3 -ESBu verify.py --part final
```

The two paths reconstruct all 70 Gauss nodes and their weights from brackets of the positive roots of $P_{70}$. They compute the degree-1,024 squared density, its second moment, the primitive, the potential and the conditional masses and moments. All comparisons are integer or rational with the rounding and interpolation bounds of Section 5.

- `legendre.py` integrates monomials, computes the weights by sums of squares, and combines endpoint estimates from separate Legendre series with bounds on their curvature.
- `cosine.py` uses products in the Legendre basis and remainders modulo $P_{70}$, computes the weights from $P_{69}$, and changes to cosine series. It tests each sum of conditional moments as a polynomial. The two enclosures require 2,327 and 2,325 of the supplied records. A cell can need a record in one proof and fall entirely in the clipped region in the other.
- `estimates.py` checks the derivative bound by Bernstein subdivision and separately by differentiating Laurent series. It checks the total cost by an upper square root and by a rational squared inequality. The common conservative constants suffice for both angular proofs.

## Data

`test.json` is the only numerical input.

| Array | Meaning |
|---|---|
| `roots` | 35 integers in decreasing order. Each $x$ brackets a positive root between $x/10^{60}$ and $(x+1)/10^{60}$. |
| `axes` | 257 integers $u_i$ for $B_0(t)=\sum_i(4i+1)u_iP_{2i}(t)$, starting at $i=0$. |
| `choices` | 2,329 triples $[i,I_+,I_-]$. Band $i$ covers the closed interval from $i\pi/8192$ to $(i+1)\pi/8192$. Each subset indexes Gauss nodes in increasing order of height from 0 to 69. |

The subsets need not be optimal or sorted. Both programs check distinctness within a subset and every necessary inequality, including bands omitted from the list. The optimizer and statistical assumptions about where a field changes sign play no role in verification.

## Finite matrices

`cells.py` and `geometry.py` enclose both unit vectors and the real cell integral on demand, then exhibit an admissible integer entry at scale $10^{24}$. Number from zero, first by band and then by longitude.

```sh
python3 -ESBu cells.py 0 2449999
python3 -ESBu cells.py --size 570000 0 569999
```

The final integers are `1001084440` and `36006311268`. The proof works for every symmetric rounding within one unit, charging $N^2/10^{24}$ against each normalized score. Lemma 6.1 bounds the continuum and cell scores for every assignment. The checker verifies the latitude counts and the analytic loss, so it need not construct a dense matrix.

## Prior computations

The arguments specific to this paper start from the two inequalities in Section 2. Their discrete search and quadrature transport have separate verification packages. This checker does not regenerate the exhaustive search. See [the comparison record at the time of the transport proof](https://github.com/nazeeh111/open-physics/blob/809c343ce025b20558e13cd2f88f86102c25795f/problems/werner-projective/PRIOR.md) for replay coverage.

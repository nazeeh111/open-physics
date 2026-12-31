# Exact tests for the pair kernel

All programs use Python 3.11 or newer and the standard library. Commands start in the paper directory or its extracted `anc` directory. No installation or network access is needed.

## One command for an entire plane

~~~sh
python3 -IB checks/plane.py checks/example.json | python3 -IB audit/plane.py checks/example.json -
~~~

The output `Verified result excluded` means no nonzero complex combination of the three supplied states can be in the pair kernel of a hypothetical seven-qubit qutrit code. It does not determine whether the code exists. The example uses a Bell pair with five fixed bits, the all-ones state and the tensor power of the unnormalized plus state. Their sum has border rank four.

To see the underlying ranks, run the first command alone.

~~~sh
python3 -IB checks/plane.py checks/example.json
~~~

The individual ranks are 34, 29 and 29. The stacked rank is 89, a drop of three. The three alternating rows are independent. These are the two hypotheses of the plane theorem. Each single vector also factors across some two-versus-five or three-versus-four partition, which excludes those individual lines.

| Verified result | What follows for this basis |
| --- | --- |
| `excluded` | No nonzero vector of the supplied plane can be in the kernel. |
| `coordinate_subspace` | Every vector in the intersection uses only generators that individually belong to the kernel. A listed product cut or an individual rank above 121 excludes that line. |
| `undecided` | The plane theorem did not apply. A successful verification confirms the calculation only. |

A single generator of rank above 121 cannot belong to the pair kernel. The code, its spin reversal and the spin reverse of the missing vector would give seven independent directions perpendicular to its error images. The dense example in the paper uses this test. Its individual ranks are 124, 29 and 29, with joint rank 179 and spin rank three. The first generator has matrix rank eight across the first three sites versus the last four.

## Supply different vectors

Give a JSON object with one of the keys `columns` or `rows`.

* `columns` holds three dictionaries from seven-bit strings to nonzero amplitudes. Absent entries are zero. A bit string lists sites in order from site 0 on the left to site 6 on the right.
* `rows` holds 128 arrays of length three. Row number 1 has label `1000000`, as site 0 is the least significant bit of the row number. Numbering starts at zero.
* Each amplitude is an integer, a quoted fraction such as `"-2/3"`, or a pair of those numbers giving real and imaginary parts. The three vectors must be linearly independent. Normalization and orthogonality are immaterial.
* The two commands above accept an input path in place of `checks/example.json`. The first also reads from standard input using `-`. The second always rereads the original file and takes either a report file or `-` for the report. The receipt contains a hash of the original input bytes and the results. Whitespace edits change the hash.

The report is a test on the proposed *missing* directions. The three columns are not interpreted as a code matrix. The method tests a continuous family at once, with no sampling of coefficients or assumed symmetry of the physical code. A common invertible local filter on the generators preserves every rank used by this test.

## Check the proof

~~~sh
python3 -IB checks/limits.py --rows
python3 -IB audit/ranks.py --rows
python3 -IB checks/controls.py
~~~

The first two programs independently generate 64 cases and return the same SHA256 digest `bc7cbea42b8827a322b12b93062c7dcb06a5159c3e0c69766e3b26575bb17ee4`. They compute the ranks over the rationals. No reduction modulo a prime is needed.

| Tag | Entries after the tag |
| --- | --- |
| far | Five multiplicities a, b, c, d, e followed by joint and spin rank |
| W | Fixed bits, single rank, increment at the vacuum |
| II | Fixed bits, product weight, active singles inside the product support, single rank, two increments. When both exceed one, the two sites, bit mask and ranks before and after adjoining the 16 columns follow. |
| III | Fixed bits, clique size, vacuum coefficient, single rank and increment |

The controls run the example from the command line, test a complex change of coordinates and two dense families, check both weaker outcomes, and require rejection of corrupted reports and malformed inputs. The largest common Gaussian factor in the controls is (2+i) to the power 127. The independent verifier removes common factors after every elimination step. To rebuild the PDF from the repository package, run `python3 -IB checks/bundle.py --replay --audit` with pdfLaTeX installed.

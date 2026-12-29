# Checking the pair-correlation bound

The proof has a short input. The 29 rows in the manuscript's table and seven scalar tests specify 36 quadratic polynomials in a parameter t. Each coefficient is a linear form on 56 moments. All files here use Python 3.10 or later and the standard library. There is no solver dependency.

In the extracted source run the following commands from the folder containing correlations.tex. In the repository, run them from the correlations folder and omit anc/ in the paths.

    python3 -IB anc/checks/reconstruct.py --compare
    python3 -IB anc/checks/verify.py
    python3 -IB anc/audit/pauli.py
    python3 -IB anc/audit/contractions.py

The first command reads directions.tex and solves for the multipliers. The option --compare also checks the result against proof.json. Omit it to reconstruct the proof without reading the integer file. The rational system has 57 equations and 37 independent columns. All 36 test multipliers must be positive and the remaining unknown c must be strictly between 1389 and 1390.

The second command checks the supplied weights directly. It adds the weighted tests, clears three coefficient rows by integer operations and compares the resulting bound by cross multiplication.

The third command reconstructs the calculation from Pauli actions on bits. It takes representatives of the local patterns and expands every binary tensor in each direction. It checks the residual at t equal to 0, 1 and −1. These are three interpolation points for degree at most two. Positivity is used only on the interval in the theorem. This implementation shares the integer file and the mathematical specification with the first checker. It imports neither the first checker nor the search code.

The fourth command checks the formulas for the triangle, determinant, symmetrized product and pair of triples against Pauli traces on four examples. These include the product word in the paper, a Bell pair with five pinned qubits, a Steane word and a dense state with complex integer amplitudes. Their normalization is common to all Pauli coefficients and cancels in the homogeneous tests. The examples do not prove the inequality for all states.

## How to read the certificate

The field "coefficients" in proof.json gives three positive integers G, H, K. The unsigned entries correspond to G b − H t a + K t² A₀. One must have 3333 H = 10000 (G + K). A record in "tests" starts with a positive integer weight, then one of the following descriptions.

| Descriptor | Polynomial |
| --- | --- |
| [operator, r, k], left, right | Gram form at left + t right, or t(1−t) times the form at right if left is the empty list |
| D, sign, mode | D with the indicated sign times 1, t or 1−t for mode 0, 1 or 2 |
| U, p, q | The quadratic form on the indicated real pair |
| T, sign | t times (17 t A₃ + 6 sign J) |

The arrays in proof.json are padded. An all-zero list and the empty list have different meanings. Orders, normalization and signs are specified in the manuscript. All 210 physical tests enter through the detection equations and the weight bound. The conclusion is necessary for existence. It supplies neither an encoder nor a general nonexistence proof.

## Rebuild the paper

In the repository run the command below from the correlations directory. It verifies the archive, extracts it into a temporary folder, invokes pdfLaTeX three times and runs all checks from the extraction.

    python3 -IB checks/bundle.py --audit

Add --match to require identical PDF bytes on the same TeX installation. Use --write to regenerate the PDF and source archive. These packaging options are not needed to read or check the mathematical proof.

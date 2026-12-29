# Checking the marginal bounds

The commands below work in the source archive after extraction. In the repository run them from the paper directory and remove the prefix anc/ from each path.

~~~sh
python3 -IB anc/checks/verify.py
python3 -IB anc/audit/catalog.py
python3 -IB anc/audit/run.py
~~~

Use Python 3.11 or later. The primary checker uses only the standard library and exact integer or rational operations. The third command compiles a C++17 helper with a compiler supporting checked 128-bit integer arithmetic such as Clang or GCC. Its executable is kept in a temporary directory for the duration of the check. Set CXX to select a compiler. The helper streams the expanded vector pairs directly to Python. The first three-copy case can take the longest.

## What the checks establish

| File | Meaning | Reproduction |
| --- | --- | --- |
| roots.txt | One 128-bit mask of tight cuts per representative | Recover all 147 primitive normals and check the ranks, supports and distinctness. The published orbit count is a mathematical input. |
| layers.txt | Three-copy positive vectors and partial traces | Compute the five triples of squared norms and test the inequality at the stated probability threshold. |
| weighted.txt | Two-copy tests with one double coefficient | Verify exact cancellation on the support and bound both exterior contributions. |
| residuals.txt | Six SHA-256 digests, weighted first and then three through seven measured sites | Compare the signed orbit coefficients, exterior counts and squared-norm weights in a common order. Both calculations also check the inequalities without relying on the hashes. |

The data in roots.txt were derived from the [SMAPO eight-vertex list](https://comopt.ifi.uni-heidelberg.de/software/SMAPO/cut/swcut_8). Bit x, numbering from zero at the low end, indicates a tight cut with the first seven membership bits given by x and the last bit zero. The completeness input is [Deza and Dutour Sikirić, Section 3](https://arxiv.org/abs/1501.05407). The manuscript states the three input inequalities from earlier work and links to their exact checks.

The primary checker also recovers the coefficients printed in Table 1, the bounds and counts in Table 2, the displayed test direction, and the exact weighted residual. Keep the TeX files together with the proof data.

## Reading the two witness files

In layers.txt a line M begins a case and gives the number of measured sites and the scale. Each B header specifies the array number, eight-digit diagram, unused-site parameters and row and column counts. It is followed by the indicated integer rows. A line E records the number of fixed measured letters, a hexadecimal word, an unused-site word and a signed multiplier. A dash means the empty word. All index positions start at zero. The section on three-copy sums gives the vector order and normalization.

In weighted.txt the opening S gives the scale. Each G line gives a quadratic form, its positive multiplier and the coordinate list on the same line. An E line lists the retained positions explicitly. The double bit occupies position five. The equations use both exterior and interior entries.

The main calculation expands alternating groups by minors. The independent program expands every tensor entry of the vectors on the row and column sides, then sums over permutations of sites. It recovers the unused-site coefficients with individual Pauli tensor selectors. It imports no routines from the primary checker. The lists use the lexicographically first representative of each signed orbit. A coefficient record contains two words, its exterior count, the multiplicity including local squared norms, and the signed integer, separated by spaces and terminated by a newline.

## Scope

These are necessary conditions on any unassisted complex code of dimension at least three. The scripts check the finite parts of the proofs. They do not establish the existence or nonexistence of the code. The example of dimension two checks all 210 Pauli compressions and has two deterministic qubits. The separate three-bit example shows why full support on each pair alone is insufficient.

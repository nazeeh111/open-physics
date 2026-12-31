# Length and location cutoffs for weighted polynomial factors

The [paper](cutoff.pdf) gives a bound for two half-line polynomials with weight exp(−t). From their combined odd number T of roots, choose (T−1)/2 occurrences. The coefficient C is defined by the minimum in (1.1). The support size r counts distinct sites in each list separately, and M is the largest modulus.

Theorem 1.1 bounds the squared coefficient by exp(O(log²(2r))) divided by max(T,M). Thus a fixed positive lower threshold on C forces both the total length and all root moduli below a quasipolynomial function of r. Examples with one distinct root show the decay powers are sharp. The result gives neither a numerical value for the absolute constant nor a support-independent bound.

The proof uses the signing and path construction in *Quantitative bounds for endpoint profiles of balanced polynomial factors*. It compares the local masses at two possible maxima and selects count changes with a weighted Cauchy matrix. The argument is by existence and does not claim a fast optimization algorithm.

## Verification

Run the following command here, or in the extracted source bundle's anc directory, with Python 3.12 and its standard library.

~~~sh
python3 -BSO software/minors.py
~~~

The verifier examines 2,707 minors across 15 matrices and checks 601 rational-function identities. It uses Gaussian rationals and directed integer square-root bounds. The cases cover nearly coincident candidates, duplicate rows, zero and conjugate poles, and the empty minor. They test the algebra of the matrix construction. The theorem is analytic.

## Typesetting

The [source bundle](arxiv/cutoff.tar.gz) has the TeX files at top level and the verifier under anc/software. Run pdfLaTeX three times on cutoff.tex with shell escape disabled. In a checkout the command below checks the source manifest, compares the archived contents and requires the rebuilt PDF to match byte for byte. Exact reproduction depends on the TeX distribution and fonts.

~~~sh
python3 -BSO build.py --match
~~~

# Positive mixtures of squared affine products in parallel quantum signal processing

[Article](positive.pdf) · [LaTeX and software archive](arxiv/positive.tar.gz) · [Finite certificates](software/finite/README.md)

How much does a little approximation help when every register gets just an affine polynomial? Each term is a product of $k$ squared affine functions, each bounded by one on $[-1,1]$. A mixture adds the terms with nonnegative weights. The cost is the sum of these weights.

The article minimizes this cost to approximate $|p|^2$, where $p$ has degree at most $k$ and interval norm at most one. It treats both the worst such target and the specific target $T_k^2$, with $T_k(\cos t)=\cos(kt)$.

## Results

At zero error the two costs are equal to the classical squared Chebyshev factor norm $Z_k$. At each fixed uniform error $0<\delta<1/2$ the logarithm of either minimum is

$$
\frac{8Gk}{\pi}-\Theta_\delta(\sqrt{\log k}),
$$

where $G$ is Catalan's constant. The saving factor tends to infinity more slowly than every positive power of $k$. Two products achieve this order. The lower bound allows any number of positive terms.

If $\sqrt\delta\,\log\log k$ tends to $d$ as $k$ tends to infinity, the fraction of the exact cost that remains tends to $\cos^2(\min(2d/\pi,\pi/2))$. At $d=\pi^2/8$ half remains. At $d=\pi^2/4$ the fraction tends to zero. This limiting curve is Figure 1. Theorem 5.1 gives a relative equivalent through the small-error transition. Theorem 7.1 gives the dependence on the remaining distance to error $1/2$. From error $1/2$ onward the constant response $\max(0,\|R\|_\infty-\delta)$ attains the minimum for each target $R$.

## Exact and finite examples

Section 4 determines the minimum for $T_2^2$ and $T_3^2$. In degree three the elementary response $(1-2\delta)T_3^2+\delta$ with its two displayed terms is already optimal. In every other degree $k\ge2$ and for every $0<\delta<1/2$, one can give the same response at lower cost.

The [128 certified pairs](software/finite/mixtures.json) use degree 4 through 32 and degrees 48, 63 and 64. Their error tolerances are 0.01, 0.05, 0.25 and 0.40. Each pair approximates the target on the entire interval. The [outward bounds](software/finite/ratios.csv) divide the cost by the elementary cost $(1-2\delta)Z_k+\delta$. For example, at $k=6$ and error $0.40$ the ratio lies between 0.4865497 and 0.4865498. These pairs provide upper bounds. Their optimality is open.

## Reproduce the certificates

Use Python 3.10 or newer. The supplied scripts require only the standard library. Run these commands from this directory in the checkout or from `anc/` in the extracted archive.

~~~sh
python3 -BSO software/finite/verify.py
python3 -BSO software/finite/check.py
python3 -BSO software/finite/generate.py --check
python3 -BSO software/finite/display.py
~~~

The first command verifies every polynomial identity and cost comparison using integers. The second also checks individual linear factors and rejection of invalid inputs. The third reproduces the proposed dyadic data using decimal arithmetic and rechecks them. The fourth prints the TeX for Figure 2. See [the data format and checks](software/finite/README.md).

The scripts implement the small-degree method in Section 4. The constructions in Sections 6 and 7 are asymptotic existence proofs. They do not supply certified finite thresholds or gate-level circuits.

## Build and verify the article

The source archive places all TeX files at the top level and the certificate materials under *anc/*. After extraction, run pdfLaTeX three times on *positive.tex* with shell escape disabled. To verify the repository release from its own directory use

~~~sh
python3 -BSO build.py --match
~~~

This checks the archive against *members.txt*, runs three clean passes from the extracted source and compares the PDF bytes. Use the matching TeX distribution and fonts for a byte comparison. To check the archive and compile without comparing PDF bytes, omit the option. The maintainer option *--write* regenerates both outputs after checking agreement with a direct build. The build tool and the member list are repository files.

## Scope

With ideal normalized filters the weights give a range-based sufficient trial count for a particular trace estimator. The polynomial approximation error consumes part of its accuracy allowance. Section 2 specifies that calculation and the additional signal access. Lower bounds for the positive mixture cost do not establish lower bounds on samples, runtime or general quantum algorithms. The claims here have mathematical proofs and the stated finite numerical checks. The archive contains no formal proof of the asymptotic theorems.

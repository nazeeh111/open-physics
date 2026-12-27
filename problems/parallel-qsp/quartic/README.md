# Closed forms for a Chebyshev signal

The [fourth paper, Section 8](../paper/energy.pdf) gives exact direct and signed optima. Each input is `[m,A,B,C]`. Write $t=T_m(x)$ and set

$$
N=\max(C,A+B+C),\qquad R(x)=\frac{A t^4+B t^2+C}{N}.
$$

Here $m\ge1$, $A>0$, $C\ge0$ and $B\ge-2\sqrt{AC}$. These tests ensure nonnegativity on the real line. Since $t^2$ ranges over $[0,1]$ on the norm interval, convexity gives the normalization. The input is an exact polynomial of degree $4m$. The two direct degrees must both equal $m$.

## Recover the minimizing factors

Multiply both factors below by $(A/N)^{1/4}$. Every named square root is the nonnegative one.

- In `opposite` mode, $r=\sqrt{C/A}$, $a=\sqrt{r/2-B/(4A)}$, $b=\sqrt{r/2+B/(4A)}$. Use $t-a-ib$ and $t+a-ib$. The exact normalized squared cost is $K_2^2=A(1+r+2a)^2/N$. The proof bounds $r,a,b$ in `radius2`, `shift` and `imag`.
- In `centered` mode, $B>2\sqrt{AC}$. Set $q=B/(2A)$ and $d=\sqrt{q^2-C/A}$. Use $t+i\sqrt{q-d}$ and $t+i\sqrt{q+d}$. The maxima coincide and $K_2=1$. The bounds on $d$ and the two imaginary parts are `offset`, `imag1` and `imag2`.

The factors are algebraic expressions. Rounding and substituting interval endpoints need not preserve the identity. In either mode `words` lists the rational coefficients of $1,t^2,t^4$ in that order. Among all finite signed sums of products of squared Chebyshev polynomials packable into two bins of degree at most $m$, these three terms minimize both amplitude and the weighted proxy. This uses the cap even on terms whose high frequencies cancel. The empty word still measures the purity.

## Replay or recompute

From the [software directory](../software/), use Python 3.12 with the standard library.

~~~sh
python3 -BO quartic_check.py ../quartic/lifted-notch.json ../quartic/lifted-notch.proof.json --bits 64
python3 -BOu quartic_batch.py ../quartic
python3 -BOu quartic_batch.py ../quartic --build --regenerate
python3 -BOu quartic_batch.py example-quartics --build
python3 -BO -m unittest -v test_quartic
~~~

To solve another case, save `[5,2,-2,1]` or your input as `filter.json` in the working directory.

~~~sh
python3 -BO quartic.py filter.json filter.proof.json --bits 96
python3 -BO quartic_check.py filter.json filter.proof.json --bits 96
python3 -BO quartic.py filter.json filter.proof.json --bits 96 --resume
~~~

Use integers or rational strings such as `"-1/2"`. For large integers, signed hexadecimal strings and fractions such as `"0x123/0x400"` avoid the runtime's decimal conversion limit. The order may also be a positive hexadecimal string. The producer accepts precision from 1 to 1024 bits and checks the result before writing. Resume verifies an existing proof against the input and requested precision. It never replaces an invalid file. Individual orders are solved directly, without a search frontier. The batch resumes per completed record.

[The independent checker](../software/quartic_check.py) uses integer and rational operations. It checks the branch, algebraic relations, radical enclosures by squaring, coefficient identity, exact input binding and precision. It applies the interpolation and dictionary theorems for optimality. It does not reconstruct the complex analysis proof. For the first nine cases [separate controls](controls/) expand the polynomial and check the power-basis solver's global interval and both word-dictionary linear programs. The weighted LP uses rounded prices, so the test requires interval overlap. The four largest cases are compressed tests only.

## Reading the [certified table](certified.csv)

The direct amplitude is $K_2^2$. The word amplitude is $(A+|B|+C)/N$. Neither amplitude measures runtime. The trial columns use $\lceil73780\,\mathrm{amplitude}^2\rceil$, with an upper bound for the direct amplitude. These suffice for sampling error $0.01$ and failure probability at most $0.05$ under independent ideal trials of $\operatorname{tr}(\rho^2 R(\rho))$. There are two copies per trial, including failed trials. The direct query counts include parity doubling in the walk convention of the paper. Word query totals are expectations under probabilities proportional to absolute coefficients.

The `W` columns separately optimize a second-moment bound times expected charge with one unit of overhead. The word probabilities for this proxy generally differ from those used for the trial columns. The quartic targets themselves have zero approximation bias. No high-degree circuit was expanded or run on a device. The examples with orders around $10^{18}$ test the representation and arithmetic.

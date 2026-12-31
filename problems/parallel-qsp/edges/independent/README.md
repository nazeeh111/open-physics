# A second verification of the eight-root reversal

From this directory, run the standalone reader in CPython 3.12.

~~~sh
python3 -BO -c 'import json,check; print(check.verify({"response":json.load(open("answer.json"))}))'
~~~

The certificate names the two rows by one-based indices. Its last three entries give the slope numerator over 4,194,304 and strict bounds on $10^{12}(K-1)$. The checker uses the exact rational coefficients. It proves that the full norm is one on the two halves of the interval. It encloses the norm of every factor by Bernstein subdivision with rational arithmetic, then compares all 35 choices up to swapping factors. Both rows require 295,133 trials under the stated rounded sufficient rule. This independent calculation does not use the logarithmic bounds or import either optimizer.

The fixed input is identical to [the main example](../perturbed.input.json). The files `objective.md`, `answer.json` and `project.json` also support the optional Z-Factor recording and replay commands. In a Z-Factor installation use a fresh run path. The verifier reads a response wrapper on standard input.

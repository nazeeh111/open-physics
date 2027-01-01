# Can different superpositions repair a failed encoder?

[Technical supplement](flags.pdf) · [LaTeX](flags.tex) · [Source bundle and programs](arxiv/flags.tar.gz) · [Test your own columns](checks/README.md) · [Handoff](../HANDOFF.md)

The input is any list of exact seven-qubit vectors. The program can rule out **all complex superpositions in their span** even when the supplied vectors have no common Pauli symmetry. It also considers their spin reversals, obtained by conjugating the amplitudes and applying Y at every site. Some inputs remain undecided.

## Three possible outcomes

- **Exclude.** A code forces at least six independent tensors after any three linear cuts. An exact upper bound of five excludes it throughout the tested region.
- **Recover.** At six, a verified witness can force the entire search into a six-dimensional space. The [earlier classification](../spaces/README.md) then gives every possible qutrit there and checks which ones were in the original span.
- **Inconclusive.** A larger bound, a failed lift or a resource limit can leave the problem open. An accepted record attests to the bounds it reports. It does not establish that every possible reconstruction was tried.

[Table 1](flags.pdf#page=6) compares four examples of equal physical dimension. In `larger`, the earlier probes left the answer unknown. The two-qubit tests now leave two qutrits in the enlarged space. Just one lies in the original span. Both fail Z on the leftmost qubit. In `diagonal`, single-qubit equations are needed to obtain the exclusion with this test.

## What makes the full problem different?

[The six choices in Figure 1](flags.pdf#page=3) explain the threshold. At equality, contracting the surviving tensors reveals the physical directions used by a solution. [Proposition 3.1](flags.pdf#page=4) shows exactly why this cannot help in the full space. For each basis word there are 98 independent ways to pair it with another word. At least 95 survive any three cuts. Their powers survive at every degree. The support still includes every basis word.

The [simple-root argument](flags.pdf#page=8) gives a second way to recover a hidden six-space. For a Gaussian rational input with alternating kernel dimension at most twelve, finite sweeps suffice without polynomial factorization. This is a mathematical bound on termination. The released software implements the earlier decision through a modular upper bound of ten and bounded tests beyond that. The [double check on repeated roots](flags.pdf#page=11) explains why retaining ordinary eigenvectors alone is unsafe.

## Verify and rebuild

From the seven-qubit project directory run

~~~sh
python3 -IB rebuild.py flags --match --audit
~~~

This checks the archived files, compiles the extracted source and runs the physical examples, adversarial controls and exact matrix-pencil examples. Omit `--match` in a different TeX environment. With only the archive, compile `flags.tex` three times with pdfLaTeX. In `anc` run `python3 -IB flags/checks/controls.py` and `python3 -IB flags/audit/pencils.py`. The archive includes the three earlier modules used by these programs.

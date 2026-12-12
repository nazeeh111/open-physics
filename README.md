# Open Physics

Public research notes on physics, with the papers, calculations and checks behind each stated result.

The [two-copy quantum cloning game](problems/two-copy-cloning/README.md) has a certified winning probability between 0.5748151562 and 0.575307117. The lower value is optimal when the two single Bell tests for each player and coordinate commute. The unrestricted optimum remains open.

[P17 · Statement](RESEARCH_PLAN.md#p17) · [Unrestricted bound](problems/two-copy-cloning/paper/accepted.pdf) · [Compatible strategies](problems/two-copy-cloning/paper/compatibility.pdf) · [Exact checks](problems/two-copy-cloning/certificate/README.md)

The Yang–Mills investigation relates the full physical threshold to the energy density. Under the stated field-theory hypotheses the two thresholds differ by at most a factor of two. [Read the proof](problems/yang-mills-existence-mass-gap/paper/ward-gap.pdf). A strictly positive lower bound for four-dimensional Yang–Mills remains open.

[P12 · Statement](RESEARCH_PLAN.md#p12) · [Read the investigation](problems/yang-mills-existence-mass-gap/README.md) · [Research plan and target index](RESEARCH_PLAN.md) · [Browse the papers](https://nazeeh111.github.io/)

## Research queue

- [P2 · Complementary correlations for a qubit and qutrit](RESEARCH_PLAN.md#p2)
- [P3 · Sharp locality dependence of quantum charging power](RESEARCH_PLAN.md#p3)
- [P4 · Universal saddle-center birth of cycler families](RESEARCH_PLAN.md#p4)
- [P5 · Subcriticality in reduced rotating convection](RESEARCH_PLAN.md#p5)
- [P6 · Sharp bandwidth bound for inverse wave imaging](RESEARCH_PLAN.md#p6)
- [P8 · Universal qubit frustration-freeness cutoff](RESEARCH_PLAN.md#p8)
- [P9 · Existence of an eleven-qubit code of dimension 33 and distance at least three](RESEARCH_PLAN.md#p9)
- [P10 · Quantum capacity of the symmetric platypus channel](RESEARCH_PLAN.md#p10)
- [P11 · Strong Holevo additivity for qutrit-to-qubit channels](RESEARCH_PLAN.md#p11)
- [P13 · Two-qutrit isoentangled mutually unbiased bases](RESEARCH_PLAN.md#p13)
- [P14 · Seven-qubit code for one logical qutrit](RESEARCH_PLAN.md#p14)
- [P15 · Bell Threshold — two-qubit Werner locality at 69.2%](RESEARCH_PLAN.md#p15)

## External proof review

The public arguments below cover the stated questions. The links distinguish the authors’ claims from checks made here.

- [P1 · Sharp six-basis entropy bound in dimension five](RESEARCH_PLAN.md#p1) · Computer-assisted argument for all states.
- [P7 · Full rank of quantum-walk average mixing](RESEARCH_PLAN.md#p7) · Kernel formula for distance-regular graphs.

### Full-path claim

- [P16 · Rung to Rail — uniform gap of the two-leg spin-½ Heisenberg ladder](RESEARCH_PLAN.md#p16) · The revised theorem covers the whole interval. The finite inputs remain to be checked independently.

## What is here

- `problems/two-copy-cloning/` holds the upper certificate, the compatibility theorem, the strategies and the formal checks.
- `problems/yang-mills-existence-mass-gap/` holds the manuscripts, numerical checks and Lean scope for the Yang–Mills investigation.
- `RESEARCH_PLAN.md` records the target index and the status of each investigation.

Each claim is tied to a paper, a script or a certificate. The problem README states what remains open.

## Repository layout

Each investigation lives in its own directory under `problems/`, named for the question it addresses.

- `RESEARCH_PLAN.md` records the target index and the status of each investigation.
- `problems/<id>/` holds one investigation and its reproduction material.

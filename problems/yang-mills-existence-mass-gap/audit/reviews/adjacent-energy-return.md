# Independent review of Three neighboring time shifts and the energy threshold of a vacuum phase

20 December 2026 · One bounded Elephant–Goldfish pass

Packet `d8153e26cca05a8a0b218fbed810ed2cf4a3fb5ec2e4f2b108b0b27430014c57`. The source `paper/adjacent-energy.tex` has SHA-256 `547f9eed4819032bd27d2960f0f918b04471d4c099b37d01d6b8d2d33cadbb48`. I verified the packet against the working files at intake and again after the mathematical checks. Both reads returned verified integrity and no stale members. Line numbers below refer to that packet.

## Intended result and verdict

For each fixed word sum, take the full mesh limit at fixed circumference before taking the chosen volume refinement. The three readings should recover its norm squared and first two energy moments. The weighted statistic should vanish exactly when every supported phase excludes $(0,g)$. With the unreduced data the author also seeks the threshold at a specified character and an existence test for a phase satisfying a fixed witness constraint. Different finite programs may use different preparations.

**The conditional implications hold.** I found no blocking mathematical defect in the three tests. The most consequential qualification concerns how much information the designation of a character already provides. The proof supplies neither a strictly positive lower bound nor a finite-data decision procedure. Its Wilson interpretation depends on the cited continuum, calibration and reconstruction inputs.

## Findings

### A1 · Medium impact on interpretation · What the designation supplies

Lines 113–121, 764–835 require the entire list of complex expectations $d_f(\chi)$ on the first slots. This list by itself determines the selected energy forms under the stated analyticity and known reflection rules. This matters if a reader expects to learn the selected threshold from the unweighted measurements with only a phase name as extra input.

Here is an independent determination. Fix an ordered label list. Multilinearity gives all its collinear expectations on strictly increasing tuples from $S=\{1+a_i\}$. With all later times fixed in $S$, the first time runs over infinitely many allowed points tending to $1$ inside its interval of analyticity. The one-variable identity theorem determines the function throughout that interval. Fix the first time below $1$ and repeat with the second. Continue with all previously chosen times strictly ordered below $1$. This determines the function on the open simplex of times between $0$ and $1$, hence throughout the connected strict-order domain. The one-insertion case follows in the same way.

Translate each whole reflected heat pair into positive time. All its positions are collinear and distinct near lag zero. The resulting expectations and their first two lag derivatives give $q_0,q_1,q_2$ with signs $+,-,+$. Even the mixed zero-lag diagonals on the entire list give mixed expectations by polarization against the empty word. Neither observation gives stability. The precision obstruction at lines 1016–1034 still applies to three readings of an isolated form.

**Resolution.** Identify the compression argument as a way to use the designation without doing analytic continuation. If a stronger claim about the information needed is intended, specify a weaker designation and show that it uniquely selects the target from the recovered character space. The theorem as a sufficiency statement survives this check.

### A2 · Low · Quantifiers at fixed circumference

Lines 338–352 state eventual inner convergence for each finite list. Lines 506–516 and 597–606 use a fixed period across infinitely many common grid lags and list indices. The cited source supplies the stronger fact. `FullVolume/Profiles.lean` 25–36 quantifies over every $p,n,v$, with the full mesh in `Nonperturbative/Continuum.lean` 28–36. `FullVolume/Strings.lean` 52–58 and `Extraction/Patch.lean` 25–29 require absence of periodic coincidences. For $P_p\ge12$, times on the two sides lie in $[-10/3,-1]$ and $[1-4\rho,10/3+4\rho]$. They cannot collide modulo the period, and within each word the slots are distinct.

**Resolution.** State this common period bound where the inner limit is used. The mesh threshold can still vary with the list and lag. The finite truncation and $2^{-k}$ tail then justify the outer limit without any common mesh threshold.

### A3 · Low · Reflection and support conventions

Lines 206–209, 225–228, 440–442 and 613–618 should be read with each copy measured from its own transformed slot set. Reflected links are a positive distance from the original positive-time slots. The complex extension also needs conjugation in $\Theta$. A geometric reflection alone would give $-1$ for the autocorrelation of the constant $i$. The convention in `binary-windows.tex` 106–107 includes conjugation.

**Resolution.** Explicitly attach the distance bound to the original event or the respective transformed slots, and specify the antilinear reflection in the complex extension. Both conventions agree with the proof.

## Checks of the main implications

- **Measurement and limits, lines 408–549.** Two separated spare links occur in disjoint plaquette factors after conditioning. The conditional sign means are $F/K_N$ and its transformed counterpart. The second difference of disagreements therefore gives the integral of $((1-e^{-hE})/h)^2$ with a positive measure on signed energies. The two fixed anchors control both tails. For $h\le\rho$ the second-moment tail relative to the anchor weight is bounded by $\sup_{|E|>R} E^2 e^{-2\rho|E|}$, tending to zero. This avoids any need for an $o(h^2)$ convergence rate for bare correlations.
- **Graph core and interval, lines 553–651.** The slab rules and cone give analyticity in each strict ordering. Positional replacement can be iterated in one slab with a fixed margin. Backward shift by $\sigma$ followed by $e^{-\sigma H}$ sends norm approximants into graph approximants. Spectral truncation supplies the dense range in graph norm. The interval test therefore reaches arbitrary bounded spectral subspaces, including continuous spectrum. The full-support argument uses continuous nonnegative tests, so exceptional characters cannot be discarded.
- **Projection and selection, lines 667–842.** The penalty excess bounds the squared distance to the resolvent minimizer. Strong convergence on each fixed input suffices because $H^r B_f$ is bounded for the indicated fixed slab. Compression of the whole product gives the correct heat pair. Projected word sums are total in the ground space. Small neighborhoods of a zero-mass character have positive measure and the squared preparation densities converge weakly by separation. No uniform rate follows.
- **Singular mixtures and finite programs, lines 853–986.** `EveryPhase/Pack.lean` 117–120, `Bid/Corners.lean` 23–30 and `OS/Slabs.lean` 153–162 give the same raw derivative replacements for every character. Thus a single sum realizes each $P(H_\xi)f_\xi$ simultaneously. The uniform exponential moment justifies polynomial density in the weighted spectral space for any Borel mixture. Continuous tests transfer exclusion to its whole support. The finite convex hull argument takes the closure of attainable vectors, correctly allowing an unattained infimum. The witness, $g$ and $b$ must be fixed across stages, and the finite maximum uses one preparation.

## Additional consequence for this Wilson input

The witness in lines 844–851 and 925–986 is useful for a general spectral system. For this particular source there is a further check. `Phase/Mixture.lean` 140–145 retains the same raw null subspace at each depth in every phase. `Euclid/Null.lean` 31–41 identifies it by all separated spectator words.

If a phase had no excitations, uniqueness of its ground state would make its reflection space one-dimensional. Its slab operators would be scalars. Decomposing a strict-time word into one-insertion slabs then factors every expectation into its one-point values. Translation invariance, symmetry and continuity extend this to all distinct placements. For each raw label $v$ the difference $v-c_\xi(v)\mathbf1$ would therefore be null, using the unit at that depth. Retention makes the same difference null in the designated phase. This forces the designated trace two-point function to be constant, contradicting `Nonperturbative/HeadlineSpec.lean` 92–95 and the same-family proof in `Nonperturbative/Headlines.lean` 19–36. Hence all these phases have excitations. Under this extra retained-null input the existence test for $m_\xi\ge g$ alone can omit the witness. The stated witness-constrained equivalence remains valid.

## Reproduction and limits

I ran the packet's `adjacent_energy_check.py` via `stack+ review show` piped to `python3 -B -`. Its assertions passed, including 378 transfer tests, 60 negative finite first moments and 225 resolvent checks. I also ran `python3 -B work/ym20/adjacent_energy_audit.py` from the project root.

- Two disjoint SU(2) neighborhoods with fixed central staples gave 900 conditional pairs. Independent quadrature and a power-series CDF agreed in the sign-product identity to a largest observed error of $1.83\times10^{-13}$. This checks conditional slices at positive coupling.
- A norm-dense restriction of a diagonal Hamiltonian passed the inequality at $3/2$ with actual edge $1$. This illustrates precisely why the graph step matters.
- For a Cantor-distributed phase with $E=1+x$ and $g=3/2$, the raw averaged residual was $-1/8$. The common filter $P(E)=2-E$ exposed a positive residual $43/320$.
- With Lebesgue phase probability and the only qualifying character at $x=1$, the common maximum at stage 32 was $2/65539$. Its infimum is zero and no square-integrable preparation attains zero.

I inspected both packet artifacts, relevant sections of `binary-windows.tex`, `marker-cost.tex` and `shrinking-probes.tex`, and the cited declarations in all 18 packet Lean files. For the source connections I also read the relevant declarations at commit `319ecd5274241200b27bb5b143a59133fd670ea6` in the local October submission, via `git show`. These included `Nonperturbative/Headlines`, `TraceExtension/WilsonTrace`, `Fields/Spectrum`, `EveryPhase/Projection`, `Extraction/Limits`, `Extraction/Patch`, `FullVolume/Discrete`, `FullVolume/Cross`, `Source/Local`, `Source/Construction`, `Labels/Reference`, `RG/History`, `Wilson/Law`, `Gauge/MatrixGroup`, `R2I/Campaign/Accepted` and `Euclid/{Null,Table,Words}`.

This pass checked mathematical reasoning and declaration dependencies. A kernel rebuild of the upstream construction, the separate `AdjacentEnergy` Lean claims at lines 1069–1074 and numerical evaluation of the full four-dimensional Wilson trajectory remain outside this review. The separate Lean file was absent from the packet. I made no edits to the reviewed inputs.

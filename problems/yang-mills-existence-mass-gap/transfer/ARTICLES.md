# Papers and research notes

[Overview](README.md) · [Verification instructions](REPLAY.md) · [Open estimates](CHALLENGES.md)

## Papers

Each row links a PDF, an editable source, a self-contained submission archive and a calculation. A calculation tests the named examples or constants. It does not verify a whole manuscript.

| Question | Result and scope | Files |
| --- | --- | --- |
| [Can a spatial shift test for a gap?](output/pdf/exchange.pdf) | Conditional single-cube criterion and a weak-coupling obstruction to comparing the two Wilson integrals by exchanging lifts of individual links. | [TeX](paper/exchange.tex) · [ZIP](output/arxiv/exchange.zip) · [Check](checks/exchange.py) |
| [Can two finite observations retain a spectrum?](output/pdf/records.pdf) | Error bound for the entire list of thermal probabilities under simulation and trace hypotheses. The smallness of the measured tail remains open. | [TeX](paper/records.tex) · [ZIP](output/arxiv/records.zip) · [Check](checks/records.py) |
| [Can the sign change with direction?](output/pdf/crossed.pdf) | Leading interaction between complementary Wilson squares, with both signs in the ordinary weakly coupled theory. The range shrinks in physical units. | [TeX](paper/crossed.tex) · [ZIP](output/arxiv/crossed.zip) · [Free box](checks/crossed.py) · [Directions](checks/tilt.py) |
| [Can one observation test for gapless phases?](output/pdf/boxes.pdf) | A fourth-power mean for one stress prediction under resampling of physical cubes. The upper bound on the continuum trajectory is open. | [TeX](paper/boxes.tex) · [ZIP](output/arxiv/boxes.zip) · [Check](checks/boxes.py) |
| [What changes under a finite group lift?](output/pdf/planes.pdf) | Plane contributions, extra transfer spectrum and Gibbs states for a marked action with a finite normal subgroup. | [TeX](paper/planes.tex) · [ZIP](output/arxiv/planes.zip) · [Check](checks/planes.py) |
| [How do pairwise bounds combine?](output/pdf/angles.pdf) | Exact optimization for ordered lists, Gaussian equality cases, integrated errors and a conditional three-strip criterion. | [TeX](paper/angles.tex) · [ZIP](output/arxiv/angles.zip) · [Check](checks/angles.py) |
| [What is the first physical excitation?](output/pdf/band.pdf) | Uniform bound at fixed spatial spacing and an analytic band near the electric limit. Explicit second-order dispersion for SU(2). | [TeX](paper/band.tex) · [ZIP](output/arxiv/band.zip) · [Check](checks/band.py) |
| [Why can uniform boundary tests fail?](output/pdf/flux.pdf) | A winding observable for a central quotient obstructs one local comparison at weak coupling. | [TeX](paper/flux.tex) · [ZIP](output/arxiv/flux.zip) · [Check](checks/flux.py) |
| [How do local probes represent renormalized words?](output/pdf/probes.pdf) | Bounded observations in a growing window under the specified multiscale and reconstruction inputs. | [TeX](paper/probes.tex) · [ZIP](output/arxiv/probes.zip) · [Check](checks/probes.py) |
| [What data remain after blocking?](output/pdf/collars.pdf) | Two reflection cuts, four finite records, and an alternative fixed physical patch. Both criteria need infrared estimates. | [TeX](paper/collars.tex) · [ZIP](output/arxiv/collars.zip) · [Check](checks/collars.py) |
| [What do the omitted links remember?](output/pdf/pinning.pdf) | At one weak-coupling Wilson step the mean conditional dependence decays exponentially, including after extra pins at sampled values. A separate estimate allows arbitrary reweighting at the test. | [TeX](paper/pinning.tex) · [ZIP](output/arxiv/pinning.zip) · [Check](checks/pinning.py) |
| [Can a rate survive arbitrarily many refinements?](output/pdf/lifts.pdf) | Under specified history estimates, central defects admit a sparse cover. Exponential conditional separation carries a first rate to finer lattices. | [TeX](paper/lifts.tex) · [ZIP](output/arxiv/lifts.zip) · [Check](checks/lifts.py) |
| [Can one lattice test continuum observables?](output/pdf/words.pdf) | A conditional passage from one infinite lattice to the spectrum in every supported phase. An update criterion for the first rate remains open for the retained law. | [TeX](paper/words.tex) · [ZIP](output/arxiv/words.zip) · [Check](checks/words.py) |
| [What changes for disconnected groups?](output/pdf/components.pdf) | Tracks the component action on the center. The specified continuum inputs also imply a simple vacuum and nonempty positive spectrum without establishing a lower gap. | [TeX](paper/components.tex) · [ZIP](output/arxiv/components.zip) · [Check](checks/components.py) |
| [How much information crosses a pair of strips?](output/pdf/cuts.pdf) | Two directions remove the end loss. Positive quadrature gives small link alphabets. The thermal trace controls a quadratic sum, leaving a stronger tail estimate open. | [TeX](paper/cuts.tex) · [ZIP](output/arxiv/cuts.zip) · [Check](checks/cuts.py) |
| [How much can the times be continued?](output/pdf/complex.pdf) | Quantitative analytic continuation from real readings, a binomial counterexample and a bound on increasing lists of marks under stated history inputs. | [TeX](paper/complex.tex) · [ZIP](output/arxiv/complex.zip) · [Check](checks/complex.py) |
| [Which three thermal integrals could detect a gap?](output/pdf/cooling.pdf) | A sharp exponent under finite-period locality and matching. The required saving in volume remains open for the interacting field. | [TeX](paper/cooling.tex) · [ZIP](output/arxiv/cooling.zip) · [Check](checks/cooling.py) |
| [How can a time boundary move?](output/pdf/advance.pdf) | Four-wall prediction and a three-wall entropy comparison on a periodic lattice. | [TeX](paper/advance.tex) · [ZIP](output/arxiv/advance.zip) · [Check](checks/advance.py) |
| [Which prediction errors can be discarded?](output/pdf/prediction.pdf) | Successive boundary comparisons and transfer to averaged phases with quantitative hypotheses. | [TeX](paper/prediction.tex) · [ZIP](output/arxiv/prediction.zip) · [Check](checks/prediction.py) |
| [How do finite observations control link variables?](output/pdf/labels.pdf) | Cell and polynomial observations with explicit costs. The magnetic example limits the proposed uniform application. | [TeX](paper/labels.tex) · [ZIP](output/arxiv/labels.zip) · [Check](checks/labels.py) |
| [Can static sectors survive an update?](output/pdf/sectors.pdf) | A local criterion on the positive spectrum allows a kernel of functions invariant under translation. | [TeX](paper/sectors.tex) · [ZIP](output/arxiv/sectors.zip) · [Check](checks/sectors.py) |
| [Can several levels remain below the comparison scale?](output/pdf/walls.pdf) | Positive expansions and a conditional comparison allowing finitely many low transfer levels. | [TeX](paper/walls.tex) · [ZIP](output/arxiv/walls.zip) · [Check](checks/walls.py) |

## Working notes

The notes retain longer derivations, failed proposals and control examples. Read their scope statements together with the [review decisions](review/dispositions.md). The numbering in a note is local to that note.

### Geometry, information and finite observations

* [Gauge geometry](investigations/geometry.md) treats local coordinates, central twists and likelihood tails in Wilson theory. [Check](checks/geometry.py)
* [Information across a time slice](investigations/information.md) includes a positive expansion at strong coupling and a gapless process matching prescribed finite observations. [Check](checks/information.py)
* [Sparse grid transmission](investigations/gauge-channel.md) studies what remains hidden after the grid is observed. [Check](checks/gauge_channel.py)
* [Finite Wilson moments](investigations/bootstrap.md) considers truncated spectral data, finite-volume inequalities and invisible low energies. [Check](checks/bootstrap.py)
* [Movable boundaries](investigations/finite.md) records a comparison whose universal application is obstructed by the magnetic example. [Check](checks/finite.py)
* [Time slabs](investigations/slab.md) treats conditional variances, posterior transfer and an odd-period obstruction. [Check](checks/slab.py)

### Pressure and scale

* [Short periods](investigations/pressure.md) bounds thermal counts along specified histories with the bare coupling unchanged. [Check](checks/pressure.py)
* [Thermal crossover](investigations/crossover.md) records a **provisional** upper comparison in §§13–19. The conditional band exchange requires further scrutiny. [Check](checks/crossover.py)
* [Sparse infrared expansion](investigations/infrared.md) distinguishes special anisotropic actions from the tuned isotropic theory and reviews subsequent approaches. [Additional controls](checks/adversarial.py)

### Stress and spectral detection

* [Stress in one November hierarchy](investigations/ward.md) tracks the translation charge, stress and the dependence on the chosen hierarchy. [Check](checks/ward.py)
* [Recovering stress from the trace anomaly](investigations/stress-flow.md) relates a projected product to the shear field under matching hypotheses. [Check](checks/stress_flow.py)
* [Time derivatives and the spectral edge](investigations/distant.md) examines frequency and angular localization. [Check](checks/distant.py)

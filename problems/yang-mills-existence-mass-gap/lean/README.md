# Formal scope and replay

This release has 214 local Lean source files and 2093 distinct scheduled axiom reports. The declared dependencies in the recorded build are drawn from the standard Lean axioms *propext*, *Classical.choice* and *Quot.sound*. The local project contains no added axioms or admitted proofs. The following modules cover parts of the analytic arguments, with the input assumptions visible in each statement. A local build does not verify the external gauge-theory construction, its physical interpretation, or the missing positive threshold.

The toolchain and manifest pin Lean and mathlib at 4.19.0. With the toolchain available, run these commands from this directory.

~~~sh
lake exe cache get
cd ..
python3 verify.py --inventory-only --lean
~~~

For a single declaration use the corresponding file with *lake env lean* after building its imports. The [release inventory](../audit/release.json) lists the per-file report counts. The source and evidence review of the separate upstream project is [here](../audit/sources.md).

## Added modules

| Module | Reports | Mathematical scope |
|---|---:|---|
| [AdaptiveWilson](AdaptiveWilson.lean) | 5 | Inserting transport factors into a group word, bounding the resulting loss and estimating tree errors. |
| [AdjacentEnergy](AdjacentEnergy.lean) | 10 | Coin and difference identities, signs of the energy polynomial, row and graph estimates, interval exclusion and quadratic minimization. |
| [AlternatingLinks](AlternatingLinks.lean) | 3 | Logarithmic determinant bound on singular values under explicit entry inequalities. |
| [AmplitudePressure](AmplitudePressure.lean) | 4 | Aggregation, sign selection, band weights and irregular scales. |
| [AngularDefect](AngularDefect.lean) | 7 | Tensor-index algebra, Abel summation and implications between scalar norm bounds. |
| [AngularPressure](AngularPressure.lean) | 10 | Frame area, radial weight, change of kernels, arcsine sign, first mode, Bernstein sign test, integer power and final contradiction. Subdivision is checked separately. |
| [AngularTrials](AngularTrials.lean) | 6 | Separation of weights, simultaneous finite trials, a uniform window bound and the extremum argument. |
| [AnnularForms](AnnularForms.lean) | 16 | Product conditional variances, mixed Haar identities, martingale sums, resolvent localization and the positive spectral cut. |
| [AxialLifts](AxialLifts.lean) | 5 | Twisted transfer, correction, adjoint and quotient-kernel identities. |
| [AxialThermal](AxialThermal.lean) | 17 | Finite displacement and geometric bounds, removal of long heat pads, relative labels, local weights, volume factors and the exchange calculation. |
| [BallInformation](BallInformation.lean) | 15 | Curl and radial energy identities, entropy powers, gamma moments and uniform loss on shrinking spectral intervals. |
| [BianchiWinding](BianchiWinding.lean) | 6 | Cube matrices and injectivity implications, propagation of the twist cost and degree counts. |
| [BinaryWindows](BinaryWindows.lean) | 10 | Disagreement increments, positive transfer symbols, common rounding, quadratic bound, iteration and interval exclusion. |
| [BoundaryRanks](BoundaryRanks.lean) | 17 | Null coefficients, entry estimates, complex rank obstruction, polynomial dimensions, projected Gram bound, sign contrast and density loss. |
| [BoundedTransfers](BoundedTransfers.lean) | 9 | Complex radii, transverse vacuum weights, positive resolvent separation and exponents. |
| [BridgeBlock](BridgeBlock.lean) | 17 | Action and duration bounds, projected comparisons, first visits and block costs. |
| [BridgeFisher](BridgeFisher.lean) | 7 | Phase cancellation, variational gradients, dispersion and the critical pressure coefficient. |
| [CalibratedRank](CalibratedRank.lean) | 8 | Diagonal selection, two cuts, isolation, clipping, common initial state and threshold comparison. |
| [CasimirBoundary](CasimirBoundary.lean) | 7 | Noncommutative quotient identities, radial bilinear cancellation, coefficients for tensor representations, Maxwell and chiral tests. |
| [CenterCutoff](CenterCutoff.lean) | 17 | Magnetic and spectral tails, character weights, overlap and positive approximation. |
| [CenterCycle](CenterCycle.lean) | 14 | Edge types, changes, entropy, neighbor weights and time blocks. |
| [CenterFluctuation](CenterFluctuation.lean) | 11 | Opposite cuts, separation, truncation, transition clipping, signed comparisons and endpoint variation. |
| [CenterFrame](CenterFrame.lean) | 14 | Weighted projections and overlap, diameter bounds, projection powers, rank and energy margins. |
| [CenterLevels](CenterLevels.lean) | 9 | Shift costs, layer averages, disk and column estimates, weight and centering. |
| [CenterMomentum](CenterMomentum.lean) | 14 | Orbit and spectral rank, multiplicities and window margins, differences and shell estimates. |
| [CenterPairing](CenterPairing.lean) | 18 | Layer costs, spectral comparison, enlarged intervals, centering and the Wilson time scale. |
| [CenterPressure](CenterPressure.lean) | 15 | Inverse and projection comparisons, response and Casimir contractions, chain estimates and the sign. |
| [CenterQuantum](CenterQuantum.lean) | 25 | Channel order, seam estimates, Gaussian determinants, entropy bounds and mode ratios. |
| [CenterRoot](CenterRoot.lean) | 15 | Root counts, detected displacement, spinor and quotient arithmetic, spectral separation and the matrix example. |
| [ChargedStars](ChargedStars.lean) | 8 | Velocity interpolation, mixed squares, real projection, commutator defect, path losses and summation of the charge budget. |
| [Circumference](Circumference.lean) | 16 | Relative momentum exclusion from uniform exponential control, a single origin for all intervals in a sector, rounding, two-sided gap geometry, halfway weights and a counterexample for signed differences. |
| [ColdBridges](ColdBridges.lean) | 10 | Bridge signs, signed comparison, cutoffs, pinned determinants and projected potential. |
| [CommonObservations](CommonObservations.lean) | 10 | Signed covariance, endpoint cancellation, thermal comparison and scale errors. |
| [CompactTransfer](CompactTransfer.lean) | 10 | Compression, slice costs, overlap and normalization, variances and oscillator estimates. |
| [CompressedPath](CompressedPath.lean) | 14 | Path precision and its dual, node and residual estimates, and Gaussian calibration. |
| [ConditionalFlux](ConditionalFlux.lean) | 22 | Centered blocking, densities under exchange, forward and backward recurrences, the two-sided residual, moment and information bounds. |
| [ConePowers](ConePowers.lean) | 10 | Cone rays, radial comparison, multiplicity compensation, entropy identity, power obstruction and infinitesimal boost identity. |
| [ConeTail](ConeTail.lean) | 14 | Midpoint, chord, reciprocal and dyadic estimates in the covariance obstruction. |
| [ConformalBand](ConformalBand.lean) | 6 | Norm estimates and iteration for a positive quadratic form, a symmetric operator and a skew operator satisfying the two indicated commutator hypotheses. |
| [CoulombScore](CoulombScore.lean) | 18 | Affine corrections, trace powers, anisotropic bounds and admissible scales. |
| [CrossingPressure](CrossingPressure.lean) | 6 | Half-arc second moment, rectangle cancellation, extension and difference identities and finite entropy estimates. |
| [CurlWeight](CurlWeight.lean) | 10 | Iteration constant, gradient contradiction, near-supremum transfer, the resolvent estimate and two logarithmic coefficients. |
| [CurrentMoments](CurrentMoments.lean) | 3 | Weighted completion of squares, absorption and the factorial recurrence for inverse moment bounds. |
| [CurvatureAverages](CurvatureAverages.lean) | 4 | Group completion, corner algebra, a tangent bound and the scaling of the corner cost. |
| [CutoffComparison](CutoffComparison.lean) | 4 | Accumulation of errors in cutoff comparisons, a bounded-rank consequence and a heat-trace step. |
| [CyclicFlux](CyclicFlux.lean) | 12 | Walsh and Ramanujan inequalities, rotated bounds, divisors and counting for integral flux transforms. |
| [CyclicInterface](CyclicInterface.lean) | 9 | Cyclic overlap, fourth moments, rotation of the mass and bond terms and absorption. |
| [CylinderCooling](CylinderCooling.lean) | 6 | Finite transitions and sums, derivative and discrepancy identities, error bounds and conditional cooling monotonicity. |
| [CylinderLines](CylinderLines.lean) | 8 | Residual, Fourier, quantile and Fisher bounds, including the physical momentum implication. |
| [DetectorBounds](DetectorBounds.lean) | 7 | Scalar bounds in positive-energy amplification, signal comparison, tensor energy and entropy estimates. |
| [DiagonalColumns](DiagonalColumns.lean) | 23 | Antipodal exchange, separated products, rank and low probability bounds, heat and interval margins. |
| [DiagonalDensity](DiagonalDensity.lean) | 9 | Rates, band widths, identities for total correlation, cost of two references and strict comparison. |
| [DiagonalResponse](DiagonalResponse.lean) | 11 | Residues, mixed differences, response, decay powers and slowly varying factors. |
| [DilutePressure](DilutePressure.lean) | 5 | Signed-band response, binary relative entropy and cell gain. |
| [DyadicBridges](DyadicBridges.lean) | 15 | Adaptive gauge interpolation, dyadic corrections, moment tests and transfer losses. |
| [ExactActivation](ExactActivation.lean) | 6 | Detector, exponent and conditional entropy budgets. |
| [FiniteQuotient](FiniteQuotient.lean) | 10 | Finite quotient cancellation, central discrepancy, likelihood terms, and the conditional risk inequality. |
| [FixedFrequency](FixedFrequency.lean) | 11 | Two-scale power choices, shell kernels, attainment of the minimum-energy root and the uniform boost bound. |
| [FlatComparison](FlatComparison.lean) | 16 | Skew and wedge identities, interpolation, barrier iteration and derivative estimates. |
| [ForestSpectrum](ForestSpectrum.lean) | 6 | Two-sided low-weight bounds from two-sided inverse-square heat decay for finite measures, with the zero atom treated separately. |
| [FourthWindow](FourthWindow.lean) | 13 | Action derivatives, annuli, Gaussian coefficients, spectral normalization and weak response. |
| [GaugeHeat](GaugeHeat.lean) | 11 | Gauge Hessian contribution, affinity, contraction, winding and critical thermal inequalities. |
| [GaugeResponse](GaugeResponse.lean) | 11 | Gauge box and entropy inequalities, derivative, precision and sparse exponents, and the signed test. |
| [GaussianFrames](GaussianFrames.lean) | 7 | Ordered distinct tuples, weak fourth-power counting, angular and polar bounds. |
| [GlobalGauges](GlobalGauges.lean) | 8 | Weighted variance frames and derivatives, energy budgets, empty exceptional sets and shell discrepancy. |
| [HarmonicTransfer](HarmonicTransfer.lean) | 11 | Frames, harmonic extension, polarized and cubic differences, convex adjustment and exponent arithmetic. |
| [HistoryInformation](HistoryInformation.lean) | 4 | Chain rule contributions, remote regions and the boundary estimate. |
| [HolonomyPressure](HolonomyPressure.lean) | 18 | Tilt parameters, transport, cubic terms, stencil and pressure comparisons. |
| [InfraredDoubling](InfraredDoubling.lean) | 3 | Iterates a dyadic ratio bound and quantifies the obstruction from a sequence of lower spectral packets. |
| [LangevinWaves](LangevinWaves.lean) | 15 | Spatial and temporal midpoint, cancellation and half-angle estimates for Langevin propagation. |
| [LatticeAliases](LatticeAliases.lean) | 15 | Analytic interpolation margins, truncation rates, dispersion and a covariance pencil. |
| [LevelResponse](LevelResponse.lean) | 9 | Signed interpolation over a cell, telescoping and an integral of the level response under a derivative hypothesis. |
| [LocalComparison](LocalComparison.lean) | 9 | Row comparisons, telescoping pressure, entropy arrays and short heat bounds. |
| [LocalCompression](LocalCompression.lean) | 15 | Projected norm conversion, moment comparisons, mixed rows, scales and sharp exponent arithmetic. |
| [LocalEnergy](LocalEnergy.lean) | 5 | Two-generator discriminant including zero curvature, absorption, the coefficient 52 and the dyadic mean-energy bound. |
| [LocalFiber](LocalFiber.lean) | 11 | Orientation, boost Jacobian, momentum rounding, margins, coverage of phases and marker bounds. |
| [LocalPreparations](LocalPreparations.lean) | 6 | Information, energy, thermal and nuclear gains and irregular scales. |
| [LogarithmicEffects](LogarithmicEffects.lean) | 7 | Scalar amplification, energy-window estimates and integral comparison for the conditional stress test. |
| [LongSeam](LongSeam.lean) | 11 | Exchange, spacings, coarse transport, terminal costs and slice frequency. |
| [LongWide](LongWide.lean) | 4 | Capped length, uniform tail, covering and average for arbitrary short-direction periods. |
| [MagneticFloor](MagneticFloor.lean) | 3 | Counting and inversion inequalities for a magnetic lower bound. |
| [MagneticPlateau](MagneticPlateau.lean) | 10 | Finite moment cancellation, stability and bounds for the cluster of low transfer levels. |
| [MeasuredHeat](MeasuredHeat.lean) | 38 | Full finite-matrix differential inequality in Sağlam’s Conjecture 6.1 at positive time and positive measurement. Includes the matrix exponential, entropy calculation, slope bound, nonnegative profiles and actual logarithmic derivatives. |
| [MomentumWindows](MomentumWindows.lean) | 9 | Chord errors, polynomial signs, interval costs and the exponents for the spectral count. |
| [MovingFront](MovingFront.lean) | 9 | Translation identities, temporal interpolation, clamped differences and growth estimates. |
| [NestedEffects](NestedEffects.lean) | 6 | Energy blocks, shrinking cuts, nested thresholds, detector contradiction and the fifth power weight. |
| [NeutralLayers](NeutralLayers.lean) | 11 | Bond and mode estimates, symmetric sums, dense and sparse planes, weighted selection and orbit counts. |
| [NeutralVolume](NeutralVolume.lean) | 22 | Seam and torus identities, dimension counts, heat and cost estimates and a two-vector determinant. |
| [NuclearObservations](NuclearObservations.lean) | 5 | Rank coefficients, slice counts, recursion and the omitted part. |
| [NullAverages](NullAverages.lean) | 18 | Null coordinates, slit and support inequalities, positive test parameters, rescalings of thin edges and the Maxwell constant. |
| [NullPairs](NullPairs.lean) | 7 | The analytic identity theorem along both parameter curves given the extension, the ellipse condition, endpoint displacement, angular separation and the scale factors. |
| [NullPrimitive](NullPrimitive.lean) | 17 | Scalar charge estimates, filter identities, three radii, shifted integrals and point and amplification lower bounds. |
| [OneColumn](OneColumn.lean) | 11 | Spin-two normalization, resolvent and difference identities, heat convexity and the threshold margin. |
| [OneTriple](OneTriple.lean) | 9 | Nine checks of the endpoint cost, charge scale, perpendicular windows, upper and lower comparisons, normalization, common phase and deterministic schedule. |
| [OrbitHeat](OrbitHeat.lean) | 7 | Gauge products, variance floor, entropy bookkeeping, the final power and projection loss. |
| [OrderedFields](OrderedFields.lean) | 8 | Removing heat pads, the ordered vector profile, bounds by energy band and steps in the heat estimate. |
| [OuterCells](OuterCells.lean) | 18 | Noncommutative factor and commutator identities, inverse and normalized preparation rules, a finite floor estimate, sign decoding, band margins and thermal scaling. |
| [OverlappingStrips](OverlappingStrips.lean) | 5 | Complementary intervals, entropy remainders, occupancy and sweep bounds. |
| [PairedMomenta](PairedMomenta.lean) | 17 | Allocation of transfer lengths, cutoff errors, reflection, signed averages, tuple volume and spectral margins. |
| [PairedPredictions](PairedPredictions.lean) | 10 | Second differences, compact energy bounds, perturbation, product replacement, spin prediction, anchor gain and shift estimates. |
| [PairedWalls](PairedWalls.lean) | 12 | Conditional square identities, the tridiagonal precision, the Perron ratio and the endpoint correction. |
| [PerimeterLimit](PerimeterLimit.lean) | 25 | Finite variance estimate, overlap, current, score and projection inequalities, induction, two secants and inverse-radius clock. |
| [PerimeterOffsets](PerimeterOffsets.lean) | 5 | Noncommuting boundary offsets, triangular change of variables and the scale estimate. |
| [PeriodicCorrections](PeriodicCorrections.lean) | 10 | Endpoint moment comparison, perturbation, the extremal triple, rate conversion, polynomial factors and absorption estimates. |
| [PeriodicPressure](PeriodicPressure.lean) | 4 | Finite diagonal mass bound, the secant weight, marked comparison and thermal absorption. |
| [PeriodicRank](PeriodicRank.lean) | 9 | Periodic comparison, transfer of an error summed over momenta, the common momentum argument and threshold arithmetic. |
| [PeriodicRows](PeriodicRows.lean) | 8 | Ordered lower limits, selection of rows, three readings and incompatibility of witnesses. |
| [PhaseContinuity](PhaseContinuity.lean) | 4 | Dyadic estimates, distance comparison and clipping in the phase parameter. |
| [PhaseOpenness](PhaseOpenness.lean) | 5 | Openness and local bounds under a continuous spectral test, global compactness and an actual zero when thresholds approach zero. |
| [PhaseWords](PhaseWords.lean) | 5 | Gram null directions, graph approximation and spectral bounds. |
| [PhysicalAxes](PhysicalAxes.lean) | 20 | Fixed-tilt powers, common-frame bounds, the matrix kernel at rest, cone coefficients, Fourier growth and spectral margins. |
| [PhysicalHeat](PhysicalHeat.lean) | 15 | Commutators, tapers, conditional heat, convex inequalities and spectral margins. |
| [PhysicalShells](PhysicalShells.lean) | 18 | Transport of coefficients, estimates through exceptional transitions, a fixed energy interval, tilted Gram identities and subspace errors. |
| [PinskerTower](PinskerTower.lean) | 4 | Projection commutation and the forward and residual estimates. |
| [PlaquetteInverse](PlaquetteInverse.lean) | 10 | Transported cube identities, center recovery, stability and finite flux entropy. |
| [PlaquetteScreening](PlaquetteScreening.lean) | 16 | Local bracket and conditional identities, rare events, nested estimates, transfer and precision powers. |
| [PolarDomain](PolarDomain.lean) | 6 | Weighted dyadic absorption, commutation through an inverse, weak graph limits and separate commutation of limits. |
| [PositiveRays](PositiveRays.lean) | 8 | Scalar identities behind the conserved profile, light-ray marginal and the three-plane test. |
| [PosteriorDistance](PosteriorDistance.lean) | 3 | Activation, variation and conditioning across one blocking step. |
| [PosteriorInformation](PosteriorInformation.lean) | 4 | Relative information inequality, multiscale summation, affinity and trace comparison. |
| [PressureChords](PressureChords.lean) | 9 | Geometry and signs in the three radii inequality, entropy increments, powers and the ground factor. |
| [PressurePhases](PressurePhases.lean) | 9 | Deficit, signed power, trace and cooling estimates for several states. |
| [QuantumCubes](QuantumCubes.lean) | 21 | Slab rows, extension energies, gauge cancellation, tilt and spectral comparisons. |
| [RadialStress](RadialStress.lean) | 22 | Tensor and charge identities, iteration of the radii, loss bounds for sparse tests and spectral moments. |
| [RankOneTransfer](RankOneTransfer.lean) | 8 | Rank reduction, completion of the observations, curvature and scalar transmission margins. |
| [RankPressure](RankPressure.lean) | 4 | Cooling, polynomial comparison and the contribution of the top levels. |
| [RareCells](RareCells.lean) | 22 | Reflection and moment estimates, tilted power selection, counting, invariant levels, stress signals and dilution. |
| [RectangleDensity](RectangleDensity.lean) | 12 | Exchange, derivatives, log mixtures, ball bounds and mixing costs. |
| [RelativeThermal](RelativeThermal.lean) | 17 | Scalar inequalities for compression and the Gram pairing, normalization, the analytic curve and bounds used for the rational integral tests. |
| [RelativeTrace](RelativeTrace.lean) | 4 | Concavity, finite-scale absorption and propagation of two flux errors. |
| [RepeatedBridges](RepeatedBridges.lean) | 6 | Cost of the repeated extension, information inequalities, alternating copies and estimates for two boundaries under the stated inputs. |
| [ReplicaBridges](ReplicaBridges.lean) | 17 | Replica rotations, shell, gauge and tail estimates and cross-ratio comparisons. |
| [ResidualEntropy](ResidualEntropy.lean) | 13 | Transfer, heat, gap and limiting estimates for the residual entropy models. |
| [ResidualInformation](ResidualInformation.lean) | 6 | Row moments, affinity, tiling and resolution estimates. |
| [RetainedBridges](RetainedBridges.lean) | 20 | Information increments, projection bounds, volume and resolution powers, exponential propagation and Green kernel identities. |
| [RotatingBridges](RotatingBridges.lean) | 23 | Projection inequalities, gradient iteration, a high spectral window, filter and moment identities, spatial differences, transfer to the strict band margin. |
| [RotationGap](RotationGap.lean) | 11 | Split-row spacing, Euclidean iteration, compact and Gaussian energy-compression recurrences, contour estimates and convergence. |
| [ScalarGrowth](ScalarGrowth.lean) | 7 | Concentration and slopes, monopole and tensor coefficients, mixed signs and the reflected bound. |
| [ScalarTransfers](ScalarTransfers.lean) | 7 | Cost of merging positive fractions, the unequal optimal pair, and a polynomial certificate of the global minimum in the leakage estimate. |
| [ScalarWeights](ScalarWeights.lean) | 8 | Form factors, boosts, shear and pair inequalities, scaling and polynomial-weight tests. |
| [SeamPressure](SeamPressure.lean) | 11 | Gram and heat identities, the odd energy comparison, the optimized scalar bound and Gaussian equality. |
| [SeamSlab](SeamSlab.lean) | 12 | Choice of layers, fan construction, cost, tilt and low-energy restriction. |
| [SectorCap](SectorCap.lean) | 6 | Cubic weight optimization, absorption at a circular boundary and the projection error. |
| [SectorEntropy](SectorEntropy.lean) | 16 | Resolvent identity, tilt, velocity and integrated estimates, empirical variance, rank bounds, paired projection, detection and density comparisons. |
| [ShapeRigidity](ShapeRigidity.lean) | 7 | Analytic orders of vanishing and their propagation through the specified inequalities. |
| [SharpInterface](SharpInterface.lean) | 13 | Root actions, segments, symmetric linearization, endpoint loss, time choice and deficits. |
| [ShearCusp](ShearCusp.lean) | 8 | Differentiation of the slit bound, monotonicity, explicit loss, contact inequality and comparison excluding a positive density. |
| [ShearFlux](ShearFlux.lean) | 9 | Four-dimensional component identities for the curl and translation flux at the level of finite jets. |
| [ShellProfiles](ShellProfiles.lean) | 17 | Fourth norm and angular estimates, prediction and dyadic rate, interval losses and the dimension of surviving directions. |
| [ShellTransmission](ShellTransmission.lean) | 6 | Scalar shell estimates and the limit of logarithmic transmission losses under the stated comparisons. |
| [ShiftedCovers](ShiftedCovers.lean) | 16 | Passage from one spectral moment to higher powers, the cover and volume algebra, cancellation of the bulk pressure and a finite Gram bound for testing one momentum. |
| [ShiftedSpectra](ShiftedSpectra.lean) | 9 | The tube and time margins, cusp coefficient, cutoff and grid arithmetic. |
| [SliceLocality](SliceLocality.lean) | 4 | Finite mixture comparisons, their moment weights and obstruction to an unnormalized plateau approximation. |
| [SliceRevelation](SliceRevelation.lean) | 10 | Erasure increments, contraction on chains, reference comparison and cubic scaling. |
| [SmoothGauge](SmoothGauge.lean) | 7 | Transport, compressed derivative and chart identities for the finite Wilson bound. |
| [SpacelikeTransfer](SpacelikeTransfer.lean) | 10 | Cone costs, oriented transfers, polarization of the null residue and the shrinking charge test. |
| [SpatialCube](SpatialCube.lean) | 2 | A pointwise bound and its passage to a spatial cube under the conditions in the module. |
| [SpatialDirichlet](SpatialDirichlet.lean) | 13 | Weighted bridge inequality, optimizer and dispersion identities, path coupling budget and the fixed lattice exponent. |
| [SpatialMoments](SpatialMoments.lean) | 7 | Radial maximization, strictness, squares, changes of weight and the summation estimates. |
| [SpatialTilt](SpatialTilt.lean) | 10 | Ring identities for the double commutator and its product, posterior variational inequality, thermal denominator, column response, two-sign gain and dilution. |
| [SpectralFlatness](SpectralFlatness.lean) | 3 | Maximum principle from a positive curvature sign above a ceiling, extension from bounded samples on a ray and finite iteration to every order. |
| [StaggeredTraces](StaggeredTraces.lean) | 7 | Complex overlap estimate, contraction budgets and finite sixth-moment bounds for the weighted factorization. The lattice transfer and limits are separate. |
| [StationaryBand](StationaryBand.lean) | 18 | Band margins, dispersion, sampling, spectral weight and rank, symmetry counts and time decay. |
| [StressContractions](StressContractions.lean) | 10 | Finite-rank Lorentz contraction identities, scalar coefficients after two divergences and the algebra in the differential inequalities. |
| [StressHeat](StressHeat.lean) | 7 | Absorption and finite-moment coefficient identities for the rapid envelope and density comparisons. |
| [StressIndependence](StressIndependence.lean) | 3 | Geometric tail, charge summability and pairing of energy bands. |
| [StressJets](StressJets.lean) | 8 | Finite moment count and cancellation, power series recurrence, iteration and heat normalization. |
| [StressMoments](StressMoments.lean) | 4 | Scale and atom operations on finite Hankel forms and equivalence of nonnegativity to a polynomial lower bound. |
| [SublinearPressure](SublinearPressure.lean) | 15 | Radial and lifting estimates, central counting, pressure and likelihood comparisons. |
| [SurfaceEntropy](SurfaceEntropy.lean) | 3 | Conditioning, exchange and boundary terms for the entropy comparison. |
| [SurfaceStatic](SurfaceStatic.lean) | 12 | Crossing stencils, parity, circle and heat estimates for thin surfaces. |
| [TemporalGradients](TemporalGradients.lean) | 13 | Angular duality and incidence, one-step contraction, Gaussian equality and temporal comparisons. |
| [ThermalCone](ThermalCone.lean) | 13 | Algebra of the aperture and rate, elliptic polynomial identities, saddle and support inequalities. |
| [ThermalCrossing](ThermalCrossing.lean) | 3 | Square, Taylor and boundary estimates in thermal continuation. |
| [ThermalEdges](ThermalEdges.lean) | 8 | Moving a heat pad, the signed interval bound, trace exponents, low-weight exclusion, boost separation and charge growth. |
| [ThermalNuclearity](ThermalNuclearity.lean) | 7 | Cancellation of the ground pressure, compression and geometric summation of singular values. |
| [ThermalRectangles](ThermalRectangles.lean) | 9 | Flavor multiplicities, determinant factors, Clifford identity, positive-time and contact terms, shell counts. |
| [ThermalSamples](ThermalSamples.lean) | 9 | Lag placement and size, high- and low-energy tails, cone bounds, reversed endpoints and error absorption. |
| [ThermalSeparation](ThermalSeparation.lean) | 5 | Residual, paired, prediction and product-reference estimates. |
| [ThermalTuning](ThermalTuning.lean) | 11 | Matched lists, pressure and rounding, volume errors, dyadic weights, radial transforms and endpoint powers. |
| [TransitionRanks](TransitionRanks.lean) | 16 | Projection loss, energy surplus, determinant extension, factorial recursion, logarithmic cost, rank comparison, perturbation margin and physical threshold. |
| [TransitionThreshold](TransitionThreshold.lean) | 11 | Interlacing, clipping and phase bins, product and support bounds, and ratios for a phase selector. |
| [TranslatedStrip](TranslatedStrip.lean) | 15 | Conditional variance, operator comparisons, characteristic roots and block-length arithmetic. |
| [TransverseEdge](TransverseEdge.lean) | 14 | Twisted momentum accounting, shell inequalities, mixed derivatives and calibration of the small parameter. |
| [TransverseWeight](TransverseWeight.lean) | 3 | Baire category passage from tests on a dense subset, the exponent recurrence and the polynomial loss in the transverse comparison. |
| [TreePressure](TreePressure.lean) | 13 | Coordinate tree identities, corner estimates and the precision per site. |
| [VariationalWilson](VariationalWilson.lean) | 5 | Conditional information envelope, coloring, subdivision and redundancy terms. |
| [VirialSample](VirialSample.lean) | 5 | Record scales for a sequence, secant inequality, exterior geometry, second-moment cancellation and the lower-bound contradiction. |
| [WallPrediction](WallPrediction.lean) | 5 | The transverse polarization, summability transfer, finite probability score and discrete strip minimization. |
| [WeightedCells](WeightedCells.lean) | 17 | Relative square-root blocks, coherent comparison, floor cost, derivative estimates and algebra of the ground-state example. |
| [WilsonCell](WilsonCell.lean) | 7 | Pressure secants, four coordinate replacements, the two-shape bound and an induction for attainable divisors. |
| [WilsonCircles](WilsonCircles.lean) | 9 | Oscillator precision, projected compression, tangent and normal costs and axis exchange. |
| [WilsonCounts](WilsonCounts.lean) | 5 | Dimension, rank, cost and averaged-cost inequalities in the counting argument. |
| [WilsonZeroModes](WilsonZeroModes.lean) | 9 | Dispersion modes, curvature and mean penalties, interlacing, deficit and fixed-level heat estimates. |
| [WindowPropagation](WindowPropagation.lean) | 2 | Relative lower-bound propagation through the specified sequence of ultraviolet windows. |
| [WindowTransfer](WindowTransfer.lean) | 8 | Chebyshev lower bound and spectral passage for a signed-energy variable with a positive measure. |

## Earlier builds and proofs

## Ward comparison

The December 12 additions use the existing Lean 4.19.0 and mathlib v4.19.0 pin. For the [paper](../paper/ward-gap.pdf), run the following from this directory after obtaining the pinned dependencies.

```sh
lake build WardStrip WardSpectrum
lake env lean -DwarningAsError=true WardAcceptance.lean
```

* [WardStrip.estimate](WardStrip.lean) proves the analytic estimate of Lemma 2.1 for a complex function holomorphic on the union of the strip and the two half-planes, continuous on its closure and satisfying the stated decay there. This includes the annulus map, the two kinds of boundary and the maximum modulus argument.
* [WardSpectrum.full](WardSpectrum.lean) proves that the spectral integral estimates corresponding to (2.3) imply vanishing of the bounded projection on the full space. The hypothesis gives a finite measure for each word and identifies the projection norm squared with its measure on the open interval. The proof allows the constants and onset times to vary with the word and subthreshold rate. `witness` extracts a finite window of positive measure bounded away from zero from any positive-energy mass.
* [WardAcceptance](WardAcceptance.lean) imports and applies both at separately stated types. A Dirac measure at energy one satisfies the decay hypothesis with parameter two and gives nonzero mass to the interval with the right endpoint included. The upper endpoint must remain open.

All nine new proof declarations and three acceptance checks compiled. Their axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. No admissions, custom axioms or native computation enter these proofs. The field construction, Ward identity, derivation of the analytic and spectral hypotheses, fixed-interval test, small-weight estimate and examples are outside these Lean declarations. In particular the positive Yang–Mills rate is still missing.

## Earlier verification

The project pins Lean 4.19.0 and mathlib v4.19.0. The December 3 clean build compiled all fifteen project modules from empty project outputs against the pinned dependency cache. It completed 2,208 jobs without warnings. All 56 audited declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.

From this directory, run the build and print the declaration audits as needed.

```sh
lake exe cache get
lake build
lake env lean EventDistance.lean
lake env lean RectangularWeights.lean
lake env lean FisherBound.lean
lake env lean WallContraction.lean
```

On December 2, 2026, the two original modules compiled into a new empty output directory. An ordinary `lake build` also exited successfully in an isolated dependency tree with empty project outputs and a populated pinned mathlib cache (1,374 jobs accepted, no warnings). The published source modules match those build inputs. The direct invocations print the axiom audit. The four original declarations depend on `propext`, `Classical.choice` and `Quot.sound`.

* `RectangularWeights.complementary_product` proves the product of complementary tree-level inverse couplings equals the square of the common inverse coupling for four arbitrary positive lengths. `capped_pair` proves two bounded complementary weights bound the common inverse coupling. The inputs are real numbers.
* `EventDistance.tendsTo_one` treats functions assigning numbers in [0,1] to events. Under a fixed domination constant and concentration on events of arbitrarily small reference mass, the supremum of absolute probability differences tends to one. Taking all measurable events recovers the total variation convention in the note. This proves the last abstract implication in the bounded-coupling case. Its hypotheses about events are explicit inputs.
* `EventDistance.tendsTo_one_of_events` allows a different event at each cutoff. If its probabilities approach one and zero in the two families, event distance approaches one. This is the final implication used with growing mixed couplings. The proofs that the Wilson probabilities satisfy these limits are in the manuscript.

The Wilson action, compact Lie group orbit bounds, torus partition estimates, diverging-coupling extension, Hilbert-space reconstruction and Clay statement have no Lean proofs here. The upstream assessment was inspected at a pinned source revision. Its full proof stack was not rebuilt in this project.

The follow-up module `FisherBound` proves the quadratic-root estimate, a rational contraction deficit and a uniform strict contraction from the scalar Fisher–Casimir inequality. Its three declarations depend on the same three standard axioms. The three-target package passed an isolated ordinary build (1,422 jobs accepted). The analytic integration-by-parts inequality, group Fourier inversion, graph geometry, Wilson estimates, physical wall criterion and Gaussian calibration are mathematical proofs outside this Lean verification.

The `WallContraction` module proves mean preservation and the weighted L² contraction for arbitrary finite source and target probability spaces given the stated one-step minorization. This includes a minorization constant of one and zero-mass states. The stationary-kernel corollary iterates the norm bound to (1−c)ⁿ after n steps. These four additional declarations have only the same standard axioms. Its domain is a finite Markov kernel with real observables. Passing to continuous link variables and proving the Wilson minorization for their conditional kernel are analytic steps in the paper.

The final isolated build on December 2 started with empty project artifacts and a cached pinned dependency tree. Ordinary `lake build` rebuilt all four project libraries, exited successfully without warnings, and printed all eleven axiom audits. The four source files in that build were compared byte for byte with this release.

## Conditional update moments

`SweepMoment` proves conditional-product cancellation for finite fibers and the corresponding endomorphism polynomial identities, including telescoping one-update residuals. The physical spectral conversion, the link support bound, the SU(2) plaquette and slab estimates, and the SO(3) heat-kernel example use analytic proofs. The final five-target `lake build` rebuilt all five local modules against pinned dependencies and exited successfully without warnings (1,524 jobs). All fifteen audited declarations depend only on the three standard axioms above. To print the four additional audits, run `lake env lean SweepMoment.lean`.

## Layer bound

`LayerBound.symmetric_convex_bound` proves the finite-sequence implication behind the positive-time estimate. Its inputs are nonnegativity, a total sum bound, periodic reflection symmetry, the initial-step inequality and discrete convexity away from contact. The Wilson reflection-positivity proof that supplies those inputs is analytic. Run `lake env lean LayerBound.lean` to print all three module audits.

The clean six-module build passed without warnings on December 3 (1,526 jobs). All eighteen audited declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Action variance

`WardVariance` proves the variance identity for finite weighted observables and the half-coefficient near-equality argument. In particular, convergence of Var Y, Var J and Cov(Y,J) to d/2, 2d and d implies Var(Y−J/2) tends to zero. The Wilson integration by parts, local flat comparison and Gaussian field limit are analytic inputs outside Lean. All seven project modules passed a clean build with pinned dependencies. All 23 audited declarations use only the three standard axioms. Run `lake env lean WardVariance.lean` for this module's five audits.

## Continuum trace counting

`UVTail` proves the eventual positive-window mass and its relative limit for a locally finite Borel measure with the specified regularly varying cumulative law. Its three declarations are part of a successful eight-module clean build (1,629 jobs). All 26 audits depend only on the standard three axioms. The Tauberian deduction of the cumulative law, the stress tensor spectral representation and the infrared constraints are analytic. The upstream continuum construction uses a different pinned verification package. Run `lake env lean UVTail.lean` to inspect the three new audits.

## Cubic averaging and phase selection

`CubicDetection` verifies the vector-valued Vandermonde cancellation for distinct complex nodes. `PhaseSupport` proves that a continuous nonnegative function of a phase vanishes everywhere if it has zero expectation under a full-support probability measure. It also bounds the pointwise error in terms of a neighborhood mass and modulus of continuity. The clean ten-module build exited successfully (2,198 jobs) and all 31 declaration audits use only the three standard axioms. The relativistic representation, spectrum reduction, Wilson sweep and application to the upstream phase hierarchy remain analytic. Run `lake env lean CubicDetection.lean` and `lake env lean PhaseSupport.lean` for their audits.


## Time propagation in an ordered sweep

`TimeVariation` bounds the displacement of a finite path by its total height variation when each edge satisfies the time-versus-height inequality. Removing stages preserves this bound. Repeating a height adds zero variation. Each forward–reverse sequence of heights 0, ½, 1, 1, ½, 0 contributes two, giving a bound of 2n for a path in n sweeps and 2n+1 with a terminal neighbor one step away.

The Lean theorem takes lifted time coordinates, the edge inequality and the ordering of path heights as inputs. The [finite geometry checker](../sweep_test/propagation_check.py) tests Wilson co-plaquette adjacency and the fixed temporal-parity convention on periodic tori of sides 8 and 10. Run `lake env lean TimeVariation.lean` for the six declaration audits.


## Three-state bridge arithmetic

`ThreeStateBridge` enumerates the 27 state triples of a stationary two-step path for the transition matrix with diagonal 2/3 and off-diagonal 1/6 under the uniform law. Lean checks row sums, reversibility, stationarity, positive mass for each endpoint pair, and the centered eigenfunction with values −1, 0, 1 and eigenvalue 1/2.

Dividing by the variance 2/3 gives the conditional bridge error 43/72 and the improvement over the linear predictor 1/360. Dividing the raw bridge and linear errors by the even-slice integrated variance 10/9 gives 43/120 and 9/25, respectively. Lean evaluates the integrated variance from its stated eigenfunction formula. The derivation of that formula and the interpretation as a sweep bound are analytic steps. The four finite-arithmetic declarations use kernel reduction over rational numbers. Run `lake env lean ThreeStateBridge.lean` to print their axiom audits. The [Python check](../sweep_test/bridge_check.py) computes the same quantities independently.

## Periodic transfer trace

`PeriodicTrace` proves discrete log-convexity for a finite double spectral sum with two nonnegative transfer spectra and arbitrary nonnegative weights. With fixed free time m and gap lengths m−s and s, its adjacent values satisfy C(s)² ≤ C(s−1)C(s+1) for 0 < s < m. The weights may contain squared matrix elements of a fixed slab insertion and its common trace normalization. The identification of a Wilson correlation with this finite sum, or extension to a trace-class operator with infinitely many eigenvalues, requires a separate argument. The commutator identity proves that a lag-ℓ second difference equals the same trace sum with each weight multiplied by the square of the difference of the two ℓth eigenvalue powers. Nonnegative weights and spectra therefore give a nonnegative second difference, including when an exterior gap is zero. Run `lake env lean PeriodicTrace.lean` for the four declaration audits.

## Replica switching

`ReplicaSwitch` proves that twice the covariance of two real observables under a finite probability law equals the expectation of the product of their differences on two independent draws. A normalized conditional distribution may attach a decoration to the pair. Summing over decorations recovers the original product law. If an involution preserves the decorated weight and the connection event, negates the source difference on disconnected states and preserves the sink difference there, the disconnected contribution vanishes. The covariance is bounded in absolute value by twice the product of the observable bounds times the probability of connection. A fair-bit example attains the factor two.

The scalar count gives (1+2ρ)/(1−2ρ) ≤ 27/23 when ρ ≤ 1/25. For 0 ≤ q ≤ 1/256 the resulting factor 56·q·2·(3/2)·(1+2ρ)/(1−2ρ) is at most 567/736 < 1. Constructing the switch, proving the Wilson activity and connectivity estimates, and extending finite sums to compact-group integrations are separate analytic steps. The module also proves invariance of any event mass under a weight-preserving involution. If a split face implies either a bad event after switching or one of seven fixed mixed events, the mass of the split is at most d+7h given the original bad-event bound d and a bound h for each mixed event. The events may overlap. Run `lake env lean ReplicaSwitch.lean` for the eight audits.

## Escape time for aligned updates

`EscapeTime` proves a scalar comparison for a sequence with initial value s(0) ≥ 0 and update bound s(i+1) ≤ s(i)/(1−cs(i)), with c ≥ 0. The proof establishes positivity of each required denominator and gives s(j) ≤ s(0)/(1−jcs(0)) whenever jcs(0) < 1. If s(0) > 0, doubling requires jcs(0) ≥ 1/2. Applying this estimate to a particular sampler requires a separate proof of its one-step bound. Run `lake env lean EscapeTime.lean` for the three audits.

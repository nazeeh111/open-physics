import Cloning

/-! External use of the declarations with all operative hypotheses visible.
Run with lake env lean -DwarningAsError=true Acceptance.lean. -/

open scoped RealInnerProductSpace
open Cloning

noncomputable section

/-- The three-class quotient really has the claimed eigenvalue. -/
theorem cubicWitness : ∃ (t a b c : ℝ),
    t^3 - 14*t^2 + 47*t - 26 = 0 ∧ 9 < t ∧
    0 < a ∧ 0 < b ∧ 0 < c ∧
    4*a + 2*c = t*a ∧ 5*b + 4*c = t*b ∧ a + 4*b + 5*c = t*c := by
  obtain ⟨s,hs⟩ := root_exists
  obtain ⟨ha,hb,hc,ex,ey,ez⟩ := hs.quotient
  refine ⟨s+4,2*(s-1),4*s,s*(s-1),hs.unshift,?_,ha,hb,hc,?_,?_,?_⟩
  · linarith [hs.lo]
  · linarith only [ex]
  · linarith only [ey]
  · linarith only [ez]

/-- A change to the inverse response convention changes the gate. -/
example : Cloning.Permutation.pull (Cloning.Permutation.pull 0) ≠ 0 := by decide +kernel

/-- This is the mixed quadratic form, assuming the cap and two moment
estimates. The three final trace inputs are those of Corollary 4.2. -/
theorem compatibleForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M : E →ₗ[ℝ] E) (s : ℝ) (root : Root s)
    (sym : ∀ x y : E, ⟪M x,y⟫ = ⟪x,M y⟫) (cap : ∀ x, ‖M x‖ ≤ 2*‖x‖)
    (A B w : E) (n g T δ loss mass : ℝ)
    (hg : 0 ≤ g) (hn : ‖A‖^2 + ‖B‖^2 ≤ 2*n)
    (h1 : ⟪A,M A⟫ + ⟪B,M B⟫ ≤ ‖A‖^2 + ‖B‖^2)
    (h2 : ‖M A‖^2 + ‖M B‖^2 ≤ 5*(‖A‖^2 + ‖B‖^2) - 2*T)
    (cover : δ ≤ 2*n - (‖A‖^2+‖B‖^2) + ‖A-B‖^2 - g)
    (pauli : loss + mass/10 ≤ 4*δ + 11*g)
    (transfer : 2*n - loss - 12*(2*n - (‖A‖^2+‖B‖^2)) - mass/10 ≤ T) :
    n - g + 8*⟪(2:ℝ)⁻¹ • (A+B),w⟫ + ⟪w,M w⟫ ≤ s*(n+‖w‖^2) :=
  mixedUpper M s root sym cap A B w n g T hg hn h1 h2
    (totalTrace _ _ _ _ _ _ _ _ cover pauli transfer)

/-- The published rational coefficient totals suffice. Their computation
from the external integer file is outside Lean. -/
theorem certificateImplication {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [SeminormedAddCommGroup E] (v : κ → E) (r m : ι → ℝ) (a b p : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 2*a+2*b=1)
    (hm : ∀ i, |m i| ≤ 1/2)
    (hr : ∑ i, |r i| = 53646195035204206613216)
    (identity : 4*(10^14)^2*p + 4*∑ j, ‖v j‖^2 =
       46024515712934785225154888576*a + 46024515665220009248408885440*b + ∑ i, r i*m i) :
    p ≤ 1438267792472806888417546931 / 2500000000000000000000000000 :=
  Certificate.integerBound v r m a b p ha hb ht hm hr.le identity

end

#print axioms cubicWitness
#print axioms Cloning.Root.largest
#print axioms Cloning.Root.resolvent
#print axioms Cloning.Permutation.orthogonal
#print axioms Cloning.Permutation.coincidence
#print axioms Cloning.Permutation.rowCertificate
#print axioms Cloning.Private.gates
#print axioms Cloning.Private.overlap
#print axioms Cloning.Private.classSums
#print axioms Cloning.Private.eigen
#print axioms Cloning.Private.majorants
#print axioms Cloning.Private.noMemoryScalar
#print axioms Cloning.Private.oneSided
#print axioms Cloning.Reflection.qubitEstimate
#print axioms Cloning.transferLoss
#print axioms compatibleForm
#print axioms Cloning.Certificate.halfBound
#print axioms Cloning.Certificate.comparison
#print axioms certificateImplication
#print axioms Cloning.Joint.commutingOverlap
#print axioms Cloning.Joint.jointCap
#print axioms Cloning.Joint.angleInterval
#print axioms Cloning.Joint.normThreshold
#print axioms Cloning.Joint.occupiedBoth
#print axioms Cloning.Blocks.inverse
#print axioms Cloning.Blocks.endpoints
#print axioms Cloning.Blocks.paired
#print axioms Cloning.Blocks.hingeBound
#print axioms Cloning.Blocks.sumGap
#print axioms Cloning.Blocks.stability
#print axioms Cloning.Variational.limitingSign
#print axioms Cloning.Variational.groupedInput
#print axioms Cloning.Variational.bootstrap
#print axioms Cloning.Variational.residual
#print axioms Cloning.Variational.concrete
#print axioms Cloning.Variational.improves
#print axioms Cloning.Clifford.parityRows
#print axioms Cloning.Clifford.exceptionalRows
#print axioms Cloning.Clifford.topRoot
#print axioms Cloning.Clifford.parityVector
#print axioms Cloning.Clifford.exceptionalVector
#print axioms Cloning.Translations.perron
#print axioms Cloning.Translations.threshold

/-- Consume the two external residual records at their exact values.
The positive masses and linear identities are the inputs supplied by
the paper and the two arithmetic checks. -/
theorem schmidtRecords {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x e : ι → ℝ) (y f : κ → ℝ) (p q a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ j, |y j| ≤ 1)
    (he : ∑ i, |e i| ≤
      1708604341313002801839273629/2164803000000000000000000000000)
    (hf : ∑ j, |f j| ≤
      6217880756204884856874954461/846573250000000000000000000000000000)
    (hp : p - 259641231/50000000 + a = ∑ i, e i*x i)
    (hq : q - 519662853/100000000 + b = ∑ j, f j*y j) :
    p < 2597/500 ∧ q < 3248/625 :=
  ⟨Schmidt.verified x e _ _ _ _ _ ha hx he hp Schmidt.margins.1,
   Schmidt.verified y f _ _ _ _ _ hb hy hf hq Schmidt.margins.2⟩

#print axioms Cloning.Schmidt.weightedNorm
#print axioms Cloning.Schmidt.gramEntry
#print axioms Cloning.Schmidt.slice
#print axioms Cloning.Schmidt.reshuffle
#print axioms Cloning.Schmidt.transposeGram
#print axioms Cloning.Schmidt.transport
#print axioms Cloning.Schmidt.supportSlice
#print axioms Cloning.Schmidt.verified
#print axioms Cloning.Schmidt.margins
#print axioms Cloning.Schmidt.comparison
#print axioms schmidtRecords

/-- A complete lower-bound witness and the original upper comparison.
The game here has unrestricted positive finite private dimensions. -/
theorem certifiedGameInterval :
    ∃ t : ℝ, t^3 - 14*t^2 + 47*t - 26 = 0 ∧
      (∀ z : ℝ, z^3 - 14*z^2 + 47*z - 26 = 0 → z ≤ t) ∧
      t/16 ∈ Game.attainable ∧ IsLUB Game.attainable (sSup Game.attainable) ∧
      (5 + Real.sqrt 17)/16 < t/16 ∧ t/16 ≤ sSup Game.attainable ∧
      sSup Game.attainable ≤ (11 + Real.sqrt 65)/32 := by
  obtain ⟨s,h⟩ := root_exists
  have win := Circuit.achievable h
  have lub := isLUB_csSup (show Game.attainable.Nonempty from ⟨_, win⟩)
    (show BddAbove Game.attainable from ⟨1, fun _ hx => (Game.score_bounds hx).2⟩)
  refine ⟨s+4,h.unshift,?_,win,lub,?_,Game.unrestricted_interval h⟩
  · intro z hz
    have hz' : poly (z - 4) = 0 := by unfold poly; linarith
    linarith [h.largest hz']
  · have hs : Real.sqrt 17 < 419/100 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)]
    linarith [h.lo]

#print axioms Cloning.Game.reversible_matrix
#print axioms Cloning.Game.pure_density
#print axioms Cloning.Circuit.counts
#print axioms Cloning.Circuit.contraction
#print axioms Cloning.Circuit.question
#print axioms Cloning.Circuit.wins
#print axioms Cloning.Circuit.achievable
#print axioms Cloning.Game.check_projection
#print axioms Cloning.Game.joint_isometry
#print axioms Cloning.Game.score_bounds
#print axioms Cloning.Game.lower_bound
#print axioms Cloning.Game.wire_product
#print axioms Cloning.Game.endpoints_product
#print axioms Cloning.Game.disregard_a
#print axioms Cloning.Game.disregard_b
#print axioms Cloning.Game.compression_bound
#print axioms Cloning.Game.four_comparison
#print axioms Cloning.Game.event_pair
#print axioms Cloning.Game.original_bound
#print axioms Cloning.Game.unrestricted_interval
#print axioms certifiedGameInterval
#print axioms Cloning.Game.scoreTraceReal
#print axioms Cloning.Game.oneTrace
#print axioms Cloning.Game.decimalEndpoints
#print axioms Cloning.Game.gapReceipt
#print axioms Cloning.Game.residualWidth
#print axioms Cloning.Prices.margins
#print axioms Cloning.Prices.obstruction
#print axioms Cloning.Prices.traceBound
#print axioms Cloning.Prices.noPrices
#print axioms Cloning.Prices.distance
#print axioms Cloning.Prices.transfer
#print axioms Cloning.BellLift.transpose
#print axioms Cloning.BellLift.contractions
#print axioms Cloning.BellLift.mixedWeight
#print axioms Cloning.BellLift.endpointSigns
#print axioms Cloning.Centered.dispersion
#print axioms Cloning.Centered.weights
#print axioms Cloning.Centered.radius
#print axioms Cloning.Centered.entry
#print axioms Cloning.Centered.rowEntry
#print axioms Cloning.Centered.reshuffle
#print axioms Cloning.Centered.window
#print axioms Cloning.Centered.weightedGram
#print axioms Cloning.Centered.slice
#print axioms Cloning.Centered.residual
#print axioms Cloning.Centered.thresholds
#print axioms Cloning.Centered.compare
#print axioms Cloning.Profile.rescale
#print axioms Cloning.Profile.combined
#print axioms Cloning.Profile.direction
#print axioms Cloning.Profile.distance
#print axioms Cloning.Profile.margins

/-- Channels attain one sixteenth of the largest real cubic root in
this game. The original upper bound applies to all channel strategies. -/
theorem certifiedCPTPInterval :
    ∃ t : ℝ, t^3 - 14*t^2 + 47*t - 26 = 0 ∧
      (∀ z : ℝ, z^3 - 14*z^2 + 47*z - 26 = 0 → z ≤ t) ∧
      t/16 ∈ Game.cptpAttainable ∧ IsLUB Game.cptpAttainable (sSup Game.cptpAttainable) ∧
      (5 + Real.sqrt 17)/16 < t/16 ∧ t/16 ≤ sSup Game.cptpAttainable ∧
      sSup Game.cptpAttainable ≤ (11 + Real.sqrt 65)/32 := by
  rw [Game.cptpScores]
  exact certifiedGameInterval

#print axioms Cloning.Game.extendColumns
#print axioms Cloning.Game.embeddedDensity
#print axioms Cloning.Game.dilateScore
#print axioms Cloning.Game.channelScores
#print axioms Cloning.Game.choiCriterion
#print axioms Cloning.Game.krausTrace
#print axioms Cloning.Game.isometryChannel
#print axioms Cloning.Game.stackChannel
#print axioms Cloning.Game.testDiscard
#print axioms Cloning.Game.receiveStack
#print axioms Cloning.Game.cptpViaKraus
#print axioms Cloning.Game.cptpScores
#print axioms Cloning.Game.transposeAction
#print axioms Cloning.Game.transposeRejected
#print axioms certifiedCPTPInterval

/-- The sharper four-question upper bound from two simultaneous
three-question inequalities. No certificate expansion is assumed. -/
theorem certifiedAnalyticInterval :
    ∃ t : ℝ, t^3 - 14*t^2 + 47*t - 26 = 0 ∧
      (∀ z : ℝ, z^3 - 14*z^2 + 47*z - 26 = 0 → z ≤ t) ∧
      t/16 ∈ Game.cptpAttainable ∧ IsLUB Game.cptpAttainable (sSup Game.cptpAttainable) ∧
      (5 + Real.sqrt 17)/16 < t/16 ∧ t/16 ≤ sSup Game.cptpAttainable ∧
      sSup Game.cptpAttainable < 577956458392242 / 10^15 := by
  obtain ⟨t,ht,lt,win,hg,lo,le,_⟩ := certifiedCPTPInterval
  obtain ⟨s,hs⟩ := Cloning.root_exists
  exact ⟨t,ht,lt,win,hg,lo,le,(Game.Triangle.interval s hs).2.2⟩

#print axioms Cloning.Game.Triangle.compareScaled
#print axioms Cloning.Game.Triangle.endpoint
#print axioms Cloning.Game.Triangle.joint
#print axioms Cloning.Game.Triangle.channel_bound
#print axioms Cloning.Game.Triangle.interval
#print axioms Cloning.Game.Triangle.vectorScores
#print axioms Cloning.Game.Triangle.threeUpper
#print axioms Cloning.Game.Triangle.matchings
#print axioms Cloning.Game.Triangle.decode
#print axioms Cloning.Game.Triangle.accepts
#print axioms Cloning.Game.Triangle.reaches
#print axioms Cloning.Game.Triangle.faceValue
#print axioms Cloning.Game.Triangle.determinantValue
#print axioms Cloning.Game.Triangle.faceRoot
#print axioms Cloning.Game.Triangle.rootValue
#print axioms Cloning.Game.Triangle.weightedFace
#print axioms Cloning.Game.Triangle.uniformFace
#print axioms certifiedAnalyticInterval
#print axioms Cloning.Game.Triangle.chord
#print axioms Cloning.Game.Triangle.signedExclusion
#print axioms Cloning.Game.Triangle.region
#print axioms Cloning.Game.Triangle.gameRegion
#print axioms Cloning.Game.Triangle.twoRegion
#print axioms Cloning.Game.Triangle.gameTwoRegion
#print axioms Cloning.Game.Triangle.commonExclusion
#print axioms Cloning.Incidence.shifts
#print axioms Cloning.Incidence.walsh
#print axioms Cloning.Incidence.decode
#print axioms Cloning.Incidence.meanSq
#print axioms Cloning.Incidence.oneTable
#print axioms Cloning.Incidence.witness
#print axioms Cloning.Incidence.growth
#print axioms Cloning.Incidence.propagate
#print axioms Cloning.Incidence.marked
#print axioms Cloning.Incidence.neighborhoodWeight
#print axioms Cloning.Incidence.trit
#print axioms Cloning.Incidence.onePercent
#print axioms Cloning.Localization.gram
#print axioms Cloning.Localization.unit
#print axioms Cloning.Localization.interval
#print axioms Cloning.Localization.parity
#print axioms Cloning.Localization.remainder
#print axioms Cloning.Localization.high
#print axioms Cloning.Localization.opposite
#print axioms Cloning.Localization.active
#print axioms Cloning.Localization.constants
#print axioms Cloning.Localization.quotient
#print axioms Cloning.Localization.twoBlocks
#print axioms Cloning.Localization.weighted
#print axioms Cloning.Localization.finalBound
#print axioms Cloning.Records.charge
#print axioms Cloning.Records.telescope
#print axioms Cloning.Records.gentle
#print axioms Cloning.Records.transfer
#print axioms Cloning.Records.transferWeights
#print axioms Cloning.Records.distant
#print axioms Cloning.Records.flagError
#print axioms Cloning.Records.flagGap
#print axioms Cloning.Records.flagCost
#print axioms Cloning.Retest.across_of_commute
#print axioms Cloning.Retest.exchange
#print axioms Cloning.Retest.projectionLoss
#print axioms Cloning.Retest.split
#print axioms Cloning.Retest.second
#print axioms Cloning.Retest.repair
#print axioms Cloning.Retest.threshold
#print axioms Cloning.Retest.crossLower
#print axioms Cloning.Retest.collect
#print axioms Cloning.Retest.robust
#print axioms Cloning.Retest.zeroMiss
#print axioms Cloning.Neighborhood.transfer
#print axioms Cloning.Neighborhood.transfer_bound
#print axioms Cloning.Neighborhood.linearTerm
#print axioms Cloning.Neighborhood.expansion
#print axioms Cloning.Neighborhood.weak
#print axioms Cloning.Neighborhood.pivot
#print axioms Cloning.Neighborhood.bernstein
#print axioms Cloning.Neighborhood.interpolate
#print axioms Cloning.Neighborhood.interval
#print axioms Cloning.Neighborhood.stability
#print axioms Cloning.Neighborhood.contact
#print axioms Cloning.Neighborhood.columnLoss
#print axioms Cloning.Neighborhood.gramLoss
#print axioms Cloning.Neighborhood.recovered
#print axioms Cloning.Game.Triangle.massScalar
#print axioms Cloning.Game.Triangle.mass
#print axioms Cloning.Game.Triangle.gameMass
#print axioms Cloning.Variational.weighted
#print axioms Cloning.Matching.onVectors
#print axioms Cloning.Matching.bilinear
#print axioms Cloning.Matching.symmetric
#print axioms Cloning.Matching.flip
#print axioms Cloning.Matching.twoSigns
#print axioms Cloning.Matching.rowMass
#print axioms Cloning.Matching.crossMass
#print axioms Cloning.Matching.score
#print axioms Cloning.Matching.residuals
#print axioms Cloning.Matching.phase
#print axioms Cloning.Matching.harmonics
#print axioms Cloning.Matching.contact
#print axioms Cloning.Matching.stationary
#print axioms Cloning.Matching.variation
#print axioms Cloning.Matching.necessary
#print axioms Cloning.Matching.hermite
#print axioms Cloning.Matching.extra
#print axioms Cloning.Matching.margin
#print axioms Cloning.Matching.sharp
#print axioms Cloning.Matching.shift
#print axioms Cloning.Matching.fromUpdate
#print axioms Cloning.Matching.transfer
#print axioms Cloning.Matching.weightedCross
#print axioms Cloning.Matching.combine
#print axioms Cloning.OnePosition.pooled
#print axioms Cloning.OnePosition.flipped
#print axioms Cloning.OnePosition.shifted
#print axioms Cloning.OnePosition.skew
#print axioms Cloning.OnePosition.residuals
#print axioms Cloning.OnePosition.comparison
#print axioms Cloning.Game.Triangle.rangePrice
#print axioms Cloning.Game.Triangle.directedOverlap
#print axioms Cloning.Game.Triangle.mixedSquareCost
#print axioms Cloning.Game.Triangle.mixedShareScalar
#print axioms Cloning.Game.Triangle.mixedShare
#print axioms Cloning.Game.Triangle.gameMixedShare
#print axioms Cloning.Variational.neighborPrice
#print axioms Cloning.Variational.overlapRatio
#print axioms Cloning.Variational.inputMargin
#print axioms Cloning.Variational.classResidual
#print axioms Cloning.Variational.priceBound
#print axioms Cloning.Variational.priceStrict
#print axioms Cloning.Cyclic.dispersion
#print axioms Cloning.Cyclic.kernelDebit
#print axioms Cloning.Cyclic.bernstein
#print axioms Cloning.Cyclic.bernsteinMiddle
#print axioms Cloning.Cyclic.deficitEstimate
#print axioms Cloning.Cyclic.crossDebit
#print axioms Cloning.Cyclic.smallParameters
#print axioms Cloning.Cyclic.smallDiagonal
#print axioms Cloning.Cyclic.smallComparison
#print axioms Cloning.Cyclic.weightedValue
#print axioms Cloning.Cyclic.uniformCubic
#print axioms Cloning.Cyclic.weightedStrategy
#print axioms Cloning.Cyclic.endpointSquares
#print axioms Cloning.Cyclic.distanceConstant
#print axioms Cloning.Cyclic.readoutErrors
#print axioms Cloning.Diagonal.autocorrelation
#print axioms Cloning.Diagonal.twoSlots
#print axioms Cloning.Diagonal.vectorTest
#print axioms Cloning.Diagonal.subtractDiagonal
#print axioms Cloning.Diagonal.truncation
#print axioms Cloning.Diagonal.rounding
#print axioms Cloning.Diagonal.schurStep
#print axioms Cloning.Variational.diagonalBound
#print axioms Cloning.Variational.diagonalStrict
#print axioms Cloning.Agreement.supportCauchy
#print axioms Cloning.Agreement.supportEquality
#print axioms Cloning.Agreement.supportSum
#print axioms Cloning.Agreement.supportSharp
#print axioms Cloning.Agreement.pieces
#print axioms Cloning.Agreement.Arm.overlap
#print axioms Cloning.Agreement.Arm.deficit
#print axioms Cloning.Agreement.cross
#print axioms Cloning.Agreement.product
#print axioms Cloning.Agreement.aligned
#print axioms Cloning.Agreement.resolventMajorant
#print axioms Cloning.Agreement.resolventExists
#print axioms Cloning.Agreement.squareBound
#print axioms Cloning.Agreement.quadratic
#print axioms Cloning.Agreement.momentBound
#print axioms Cloning.Agreement.mul_eq_mul_right_for_weights
#print axioms Cloning.Agreement.weighted
#print axioms Cloning.Agreement.comparison
#print axioms Cloning.Agreement.equality
#print axioms Cloning.Agreement.fromSupports
#print axioms Cloning.Trines.diagonal
#print axioms Cloning.Trines.adjacent
#print axioms Cloning.Trines.zeroSum
#print axioms Cloning.Trines.uniqueThird
#print axioms Cloning.Trines.cancelPaths
#print axioms Cloning.Trines.threeBlocks
#print axioms Cloning.Trines.invariant
#print axioms Cloning.Trines.commute
#print axioms Cloning.CubicMajorant.nodes
#print axioms Cloning.CubicMajorant.scale
#print axioms Cloning.CubicMajorant.moments
#print axioms Cloning.CubicMajorant.formula
#print axioms Cloning.CubicMajorant.strict
#print axioms Cloning.CubicMajorant.obstruction
#print axioms Cloning.CubicMajorant.trueSwap

/- Two-label records. The hypotheses below separate the interval arithmetic
from the two integer matrix tests in the manuscript. -/
example {N r G t : ℝ} (hn : 0 ≤ N) (hg : G ≤ 2*N)
    (h0 : N/25 ≤ Cloning.TwoLabels.value N r G 0)
    (h1 : 16/1000*N ≤ Cloning.TwoLabels.value N r G (27/100))
    (h2 : 3/2500*N ≤ Cloning.TwoLabels.value N r G (39/100))
    (ht : 0 ≤ t) (hu : t ≤ 39/100) :
    3/2500*N ≤ N - 2*t*r - (2-t-t^2)/4*G :=
  Cloning.TwoLabels.interval hn hg h0 h1 h2 ht hu

example {N r G : ℝ} (hr : 2*r ≤ N) (hg : G ≤ 2*N)
    (cut : N/2500 ≤ N - 2*(250/649)*r - 125000/(649*524)*G) :
    0 ≤ (5191/1000)*N - 4*r - 8/(5191/1000-1)*G :=
  Cloning.TwoLabels.transverse hr hg cut

example {Q B : ℝ} (hb : 0 < B)
    (h : 0 ≤ (4+5191/1000)*B/4 - 4*Q) :
    Q/B ≤ 9191 / 16000 := Cloning.TwoLabels.transverseScore hb h

section
open Matrix Cloning.TwoBlocks

example {I J : Type*} [Fintype I] [Fintype J] (X Y : Matrix I J ℝ)
    (h : X * Yᵀ = 0) (k : Xᵀ * Y = 0) :
    fromBlocks 0 X Xᵀ 0 * fromBlocks 0 Y Yᵀ 0 = 0 :=
  liftOrthogonal X Y h k

example {I : Type*} [Fintype I] [DecidableEq I] (X U : Matrix I I ℝ)
    (hx : Xᵀ = X) (hu : U*Uᵀ = 1) :
    (dbl X (Uᵀ*X*U) + off (X*U) (X*U)ᵀ) *
      (dbl X (Uᵀ*X*U) - off (X*U) (X*U)ᵀ) = 0 :=
  reverseOne X U hx hu

example {I J : Type*} [Fintype I] (F b c : Matrix J I ℝ) :
    dbl F F * (off c b)ᵀ - (dbl F F * (off b c)ᵀ)ᵀ =
      off (F*bᵀ - (F*bᵀ)ᵀ) (F*cᵀ - (F*cᵀ)ᵀ) := exchange F b c

end

#print axioms Cloning.TwoLabels.twoTests
#print axioms Cloning.TwoLabels.arc
#print axioms Cloning.TwoLabels.quartic
#print axioms Cloning.TwoLabels.chord
#print axioms Cloning.TwoLabels.interval
#print axioms Cloning.TwoLabels.transverse
#print axioms Cloning.TwoLabels.transverseScore
#print axioms Cloning.TwoLabels.transverseOutside
#print axioms Cloning.TwoLabels.alignedOutside
#print axioms Cloning.TwoLabels.weightedGap
#print axioms Cloning.TwoLabels.cancel
#print axioms Cloning.TwoLabels.crossBound
#print axioms Cloning.TwoBlocks.offTranspose
#print axioms Cloning.TwoBlocks.dblTranspose
#print axioms Cloning.TwoBlocks.dblAdd
#print axioms Cloning.TwoBlocks.offAdd
#print axioms Cloning.TwoBlocks.dd
#print axioms Cloning.TwoBlocks.doMul
#print axioms Cloning.TwoBlocks.od
#print axioms Cloning.TwoBlocks.oo
#print axioms Cloning.TwoBlocks.liftSymm
#print axioms Cloning.TwoBlocks.liftOrthogonal
#print axioms Cloning.TwoBlocks.dblTrace
#print axioms Cloning.TwoBlocks.liftTrace
#print axioms Cloning.TwoBlocks.forward
#print axioms Cloning.TwoBlocks.forwardOverlap
#print axioms Cloning.TwoBlocks.reverseOverlap
#print axioms Cloning.TwoBlocks.reverseSquares
#print axioms Cloning.TwoBlocks.reverseSeparate
#print axioms Cloning.TwoBlocks.reverseOne
#print axioms Cloning.TwoBlocks.reverseTwo
#print axioms Cloning.TwoBlocks.exchange
#print axioms Cloning.TwoBlocks.same
#print axioms Cloning.TwoBlocks.offSq
#print axioms Cloning.TwoBlocks.dblSq
#print axioms Cloning.TwoBlocks.pairedRows
#print axioms Cloning.TwoBlocks.fullRows
#print axioms Cloning.TwoBlocks.forwardRows

/- Independent uses of the additional Gram factor, empty-word identity,
and both scalar comparisons for the extended variational bound. -/
section
open Cloning.Variational

example {I J H : Type*} [Fintype I] [Fintype J] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (R : I → H) (V : I → J → ℝ) :
    0 ≤ ∑ i, ∑ j, (∑ k, V i k * V j k) * ⟪R i,R j⟫ := correctionSquare R V

example (a b u e m s k r : ℝ) (ht : a+b=1/2)
    (h : s*a=2*u+e) (g : s*b=2*u+m) :
    r = (r-k*(4*u+e+m))+k*s/2 := cancellation a b u e m s k r ht h g

example (p a b A Q S Z u e m ee ef mm mn em : ℝ)
    (hb : b ≤ 9/32) (lo : 0 ≤ A) (high : A ≤ 38601796675418331994250240000)
    (nonneg : 0 ≤ S)
    (basic : 4*10^30*p+4*S+4*Q ≤ 4599107868472580437987410245376*a
        + 4599146738431355060094994150192*b + (9/32)*28566035146107159228752792)
    (ht : a+b=1/2)
    (mix : 519825/100000 ≤ 16*p-4 → b ≤ 5621/20000)
    (cost : 519825/100000 ≤ 16*p-4 → 153*10^20 ≤ A)
    (hr : (4*p-1)*a=2*u+e) (hj : (4*p-1)*b=2*u+m)
    (hs : (23013/10000-4*p)*A ≤ Q)
    (hd : -13153856250825160653662208*a + 15656107163305903263590400*b ≤ 4*S)
    (hz : 0 ≤ Z)
    (hi : 4*10^30*p+4*S+4*Q+Z ≤
      (4599107868472580437987410245376+4308704924462141539342933)*a+
      (4599146738431355060094994150192+4102531562350410729459172)*b+
      (1253*10^21)*(4*u+e+m)+ee+ef+mm+mn+em)
    (h₀ : ee ≤ 182817191578466836308*a)
    (h₁ : ef ≤ 33501454219274506623378*(a/4))
    (h₂ : mm ≤ 293232036645454278780*b)
    (h₃ : mn ≤ 322069241675223973164*(b/2))
    (h₄ : em ≤ 287055098881635452318456*(17/60*a+15/68*b)) :
    p < 574891572/10^9 := by
  have coarse := firstComparison p a b A Q S ht hb lo high nonneg hs basic
  have prev := coarse.trans firstStrict.1.le
  have h := extendedBound p a b A Q S Z u e m ee ef mm mn em prev ht mix cost hr hj hs
    hd hz hi h₀ h₁ h₂ h₃ h₄
  exact h.trans_lt extendedStrict.1

end

#print axioms Cloning.Game.Triangle.extendedShareScalar
#print axioms Cloning.Game.Triangle.extendedShare
#print axioms Cloning.Game.Triangle.gameExtendedShare
#print axioms Cloning.Variational.extendedRatio
#print axioms Cloning.Variational.projectedCost
#print axioms Cloning.Variational.correctionSquare
#print axioms Cloning.Variational.emptyWords
#print axioms Cloning.Variational.firstComparison
#print axioms Cloning.Variational.firstStrict
#print axioms Cloning.Variational.splitResidual
#print axioms Cloning.Variational.cancellation
#print axioms Cloning.Variational.extendedBound
#print axioms Cloning.Variational.extendedStrict

/- Price comparison on the space of records. These tests use the
scalar implications with all sign and degree restrictions visible. -/
section
open Cloning.Regularity

example (s : ℝ) (hs : 2 < s) (p q r t : ℝ) (hp : 0 < chi s)
    (h₀ : 2*chi s*(chi s-1) ≤ p+r) (h₁ : 2*chi s*(chi s-1) ≤ -(p+t))
    (h₂ : 2*chi s*(chi s-1) ≤ -(q+r)) (h₃ : 2*chi s*(chi s-1) ≤ q+t) :
    0 ≤ s^3-s^2-20*s-12 :=
  (threshold hs).mp (fourTests p q r t _ hp h₀ h₁ h₂ h₃)

example (x : ℝ) : 0 < smallD x := (threeDimensions x).2.2.2

example (s : ℝ) (hs : 2 < s) (x : ℝ) :
    s / quad s x ≤ (quad s (-x) / s) / (s^2-4) := reciprocal hs x

example : Cloning.Regularity.a (1+Real.sqrt 17) + Cloning.Regularity.b (1+Real.sqrt 17) / 2
    = 1 := originalContact

end

#print axioms Cloning.Regularity.quadPositive
#print axioms Cloning.Regularity.product
#print axioms Cloning.Regularity.reciprocal
#print axioms Cloning.Regularity.threshold
#print axioms Cloning.Regularity.pointwise
#print axioms Cloning.Regularity.originalContact
#print axioms Cloning.Regularity.twoComponents
#print axioms Cloning.Regularity.signedProbes
#print axioms Cloning.Regularity.separate
#print axioms Cloning.Regularity.fourTests
#print axioms Cloning.Regularity.normalizedBound
#print axioms Cloning.Regularity.pairedAngle
#print axioms Cloning.Regularity.polyPos
#print axioms Cloning.Regularity.threeDimensions
#print axioms Cloning.Regularity.phaseDiscriminant
#print axioms Cloning.Regularity.phaseMonotone
#print axioms Cloning.Regularity.transferLoss

/- The cell test applies on arbitrary finite real record spaces. -/
section
open Cloning.PrivateLabel

example {I J D E : Type*} [Fintype I] [Fintype J] [Fintype D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (P : Partition I E) (Q : Partition J E)
    (hc : ∀ i j x, P.op i (Q.op j x) = Q.op j (P.op i x))
    (x : I → D → E) (y : J → D → E)
    (hx : ∀ i a, P.op i (x i a) = x i a)
    (hy : ∀ j b, Q.op j (y j b) = y j b)
    (G : I → D → D → ℝ) (H : J → D → D → ℝ)
    (K : I → J → D → D → ℝ)
    (hp : ∀ i j u, 0 ≤ Cloning.Diagonal.form (cell (G i) (H j) (K i j)) u) :
    0 ≤ (∑ i, pairForm (G i) (x i) (x i)) + (∑ j, pairForm (H j) (y j) (y j)) +
      2 * ∑ i, ∑ j, pairForm (K i j) (x i) (y j) :=
  Cloning.PrivateLabel.comparison P Q hc x y hx hy G H K hp

example (N W Q B w : ℝ) (hN : 0 < N) (hB : 0 ≤ B) (hw : 574815/1000000 ≤ w)
    (hc : Q ≤ (4+519704/100000-16*w)*B) (ht : 31/10000*N ≤ Q + 13*W) :
    31/130000 ≤ W/N := by
  have hv := Cloning.PrivateLabel.cost_nonpos (519704/100000) w B Q hB
    (Cloning.PrivateLabel.thresholds.2.le.trans hw) hc
  exact error_probability N W Q hN hv ht

end

#print axioms Cloning.PrivateLabel.project_inner
#print axioms Cloning.PrivateLabel.pair_inner
#print axioms Cloning.PrivateLabel.partition_form
#print axioms Cloning.PrivateLabel.cell_nonneg
#print axioms Cloning.PrivateLabel.comparison
#print axioms Cloning.PrivateLabel.wrong_mass
#print axioms Cloning.PrivateLabel.noisy_transfer
#print axioms Cloning.PrivateLabel.perfect
#print axioms Cloning.PrivateLabel.either_list
#print axioms Cloning.PrivateLabel.endpoints
#print axioms Cloning.PrivateLabel.cost_nonpos
#print axioms Cloning.PrivateLabel.error_probability
#print axioms Cloning.PrivateLabel.thresholds

/- One address per label. The record index can include both private factors. -/
section
open Cloning.Address
example {D : Type*} [Fintype D] (s : ℝ) (hs : 5 ≤ s)
    (χ : Four → Four → ℝ) (X : RecordArray D) (Z : Four × D → Four → ℝ)
    (hχ : ∀ i r, χ i r ^ 2 = 1)
    (ho : rowOrth X) (ho' : rowOrth (exchange X))
    (hZ : ∀ i j, i ≠ j → ∑ q, Z q i * Z q j = 0) :
    0 ≤ s*(mass X + ∑ q, ∑ i, Z q i^2) -
      4*(∑ q, ∑ i, signs χ X q i * Z q i) -
      price s * ∑ q, ((((∑ i, signs χ X q i)/2)+(∑ i, Z q i))^2+
        (((∑ i, signs χ (exchange X) q i)/2)+Z q q.1)^2) :=
  four_address_bound (by linarith) (uniform_boundary hs).le χ X Z hχ ho ho' hZ

example {s : ℝ} (hs : 4 ≤ s) (j : Four) :
    column s j (attaining s j) (attaining s j) (unitColumn j) = 0 :=
  column_attain hs j

example {s : ℝ} (hs : 4 ≤ s) (h : Cloning.Clifford.quartic (s+4) = 0) :
    price s = 4/(s-1) := uniform_price hs h

end

#print axioms Cloning.Address.den_pos
#print axioms Cloning.Address.aux_pos
#print axioms Cloning.Address.contact
#print axioms Cloning.Address.coeffs
#print axioms Cloning.Address.coeff_sum
#print axioms Cloning.Address.difference_pos
#print axioms Cloning.Address.uniform_price
#print axioms Cloning.Address.uniform_boundary
#print axioms Cloning.Address.translate
#print axioms Cloning.Address.split_head
#print axioms Cloning.Address.single_square
#print axioms Cloning.Address.reduced_nonneg
#print axioms Cloning.Address.mean_nonneg
#print axioms Cloning.Address.equality_mean
#print axioms Cloning.Address.off_nonneg
#print axioms Cloning.Address.local_split
#print axioms Cloning.Address.local_nonneg
#print axioms Cloning.Address.local_attain
#print axioms Cloning.Address.supported_pair
#print axioms Cloning.Address.shared_term
#print axioms Cloning.Address.after_addback
#print axioms Cloning.Address.ordered_sum
#print axioms Cloning.Address.column_nonneg
#print axioms Cloning.Address.column_attain
#print axioms Cloning.Address.sign_norm
#print axioms Cloning.Address.address_nonneg
#print axioms Cloning.Address.exchange_mass
#print axioms Cloning.Address.signed_mass
#print axioms Cloning.Address.four_address_bound
#print axioms Cloning.Address.uniform_parameters
#print axioms Cloning.Address.projection_sum
#print axioms Cloning.Address.cubic_controls
#print axioms Cloning.Address.quadratic_controls

section
open Cloning.Spectral

example {x v z a : ℝ} (hx : x^2 ≤ 1)
    (h₁ : |x|/16 ≤ v) (h₂ : (1-x^2)/32 ≤ 1-v)
    (hz : 9*v^2*(1-v^2)/16/2 ≤ |z|) (ha : 1/2^6 ≤ a) :
    eta x / 2^36 ≤ a*z^2 :=
  spectral_weight hx (by linarith [coordinate_gap hx h₁ h₂]) ha

example {m : ℕ} {M R E l s : ℝ} (hM : 0 ≤ M) (hR : 4 ≤ R)
    (c u : ℕ → ℝ) (hc : ∀ k ≤ m+9, |c k| ≤ 2*M)
    (hu : ∀ k ≤ m+9, |u k| ≤ R^k)
    (hval : 1 ≤ |∑ k ∈ Finset.range (m+9+1), c k * u k|)
    (he : M/2^39 ≤ E) (hl : s ≤ l) (hs : 5 ≤ s)
    (hpass : E/2 ≤ (l-s)/8+2*((l-s)/(s-2)^2)) :
    1/(2^41*R^(m+9))/2 ≤ l-s :=
  threshold_gap hl hs (interpolation_loss hM hR c u hc hu hval he) hpass

end

#print axioms Cloning.Spectral.parameters
#print axioms Cloning.Spectral.amplitude
#print axioms Cloning.Spectral.weak_contact
#print axioms Cloning.Spectral.strong_contact
#print axioms Cloning.Spectral.plane
#print axioms Cloning.Spectral.determinant
#print axioms Cloning.Spectral.diagonal_difference
#print axioms Cloning.Spectral.smaller_branch
#print axioms Cloning.Spectral.larger_branch
#print axioms Cloning.Spectral.coordinate_gap
#print axioms Cloning.Spectral.two_signs
#print axioms Cloning.Spectral.spectral_weight
#print axioms Cloning.Spectral.shift
#print axioms Cloning.Spectral.shifted_cost
#print axioms Cloning.Spectral.cosine_bound
#print axioms Cloning.Spectral.interpolation_loss
#print axioms Cloning.Spectral.node_charge
#print axioms Cloning.Spectral.threshold_gap
#print axioms Cloning.Spectral.majorizing_error

section
open Cloning.Directions
open Cloning.PrivateLabel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

example (x y : Slot → Slot → E) (L : Slot → ℝ)
    (ho : ∀ j k, j ≠ k → ∑ l, ⟪x l j,y l k⟫ = 0) :
    (∑ h, ∑ l, L (mix h l) * ⟪walsh x h l,walsh y h l⟫) =
      (∑ h, ∑ l, ((∑ i, L i)/4) * ⟪walsh x h l,walsh y h l⟫) :=
  walsh_mean x y L ho

example {K D : Type*} [Fintype K] [Fintype D]
    (P : Partition Slot E) (w : Slot → K → D → ℝ)
    (s : Slot → K → Slot) (y : Slot → D → E) (G : D → D → ℝ) (x : Slot → K → E)
    (mom : ∀ i a b, ∑ k, w i k a * w i k b = G a b)
    (ho : ∀ i k j r, j ≠ r →
      ⟪P.op i (combine (w i k) (y j)),P.op i (combine (w i k) (y r))⟫ = 0)
    (hx : ∀ i k, P.op i (x i k) = x i k) :
    0 ≤ (∑ i, ∑ k, (‖x i k‖^2-2*⟪x i k,translated (character (s i k)) (w i k) y⟫))
      + ∑ j, pairForm G (y j) (y j) :=
  common_bound P w (fun i k => character (s i k)) y G x mom
    (fun i k => character_sq (s i k)) ho hx

example {s m R Q : ℝ} (hs : Cloning.Root s) (hm : 0 ≤ m) (hr : 0 ≤ R)
    (h : m/10^6/2 ≤ 2/s*(Q-R)) : m/10^6 ≤ Q := by
  obtain ⟨hl,hu,_⟩ := uniform_parameters hs
  exact lift_gap (by linarith) hu hm hr h

end

#print axioms Cloning.Directions.combine_inner
#print axioms Cloning.Directions.combine_moment
#print axioms Cloning.Directions.map_combine
#print axioms Cloning.Directions.signs
#print axioms Cloning.Directions.projected_energy
#print axioms Cloning.Directions.square_identity
#print axioms Cloning.Directions.common_bound
#print axioms Cloning.Directions.common_signs
#print axioms Cloning.Directions.mix_twice
#print axioms Cloning.Directions.character_sq
#print axioms Cloning.Directions.character_prod
#print axioms Cloning.Directions.walsh_reindex
#print axioms Cloning.Directions.walsh_cost
#print axioms Cloning.Directions.walsh_mean
#print axioms Cloning.Directions.signed_average
#print axioms Cloning.Directions.common_rectangle
#print axioms Cloning.Directions.separation
#print axioms Cloning.Directions.deletion_estimate
#print axioms Cloning.Directions.quartic_controls
#print axioms Cloning.Directions.lift_gap
#print axioms Cloning.Directions.orthogonal_price
#print axioms Cloning.Directions.uniform_parameters

section
open Cloning.Pinching

example {s h budget : ℝ} (hs : Cloning.Root s)
    (hg : budget ≤ 2*s-4*(64/67)^2)
    (ht : 2*(8/(s-1)*(1+64/67)*243/268) ≤ budget+2*h) :
    70682410/10^10 < h :=
  lt_of_lt_of_le (entry hs).1 (forced hg ht)

example {x y c l M u : ℝ} (hc : 1/2 ≤ c) (hl : 0 ≤ l)
    (hu : l ≤ 1) (hm : 1/2 ≤ M) (hv : M ≤ 1)
    (hd : u^2 = l^2*(1-M^2)*(1-M^2)/4) :
    (l*(1+M*M)/2+u)*x^2+(l*(1+M*M)/2-u)*y^2+2*edge c l M M*x*y ≤
      (c^2+l*(1+c)*(1+M)/2)*(x^2+y^2) :=
  angular hc hl hu hm le_rfl hv hd

example {z d a b : ℝ} (hz : 0 < z) (hd : 0 < d)
    (ha : 0 < a) (hb : 0 < b) (hu : z ≤ 1/3) (h : b < a) :
    d*(a*b/(3*d*a^2*(1+z))+3*b^2/(d*a*b*(1+z)/z)) < 1 :=
  (matching hd ha hb hz hu h).2.2

end

#print axioms Cloning.Pinching.label_bound
#print axioms Cloning.Pinching.overlap
#print axioms Cloning.Pinching.square_cut
#print axioms Cloning.Pinching.rayleigh
#print axioms Cloning.Pinching.edge_bound
#print axioms Cloning.Pinching.radial_bound
#print axioms Cloning.Pinching.angular
#print axioms Cloning.Pinching.extreme
#print axioms Cloning.Pinching.stationary
#print axioms Cloning.Pinching.slope
#print axioms Cloning.Pinching.last_slope
#print axioms Cloning.Pinching.norm_cost
#print axioms Cloning.Pinching.pair_map
#print axioms Cloning.Pinching.pair_geometry
#print axioms Cloning.Pinching.forced
#print axioms Cloning.Pinching.decreasing
#print axioms Cloning.Pinching.primal_ratios
#print axioms Cloning.Pinching.primal_entry
#print axioms Cloning.Pinching.primal_remainder
#print axioms Cloning.Pinching.trial_lower
#print axioms Cloning.Pinching.rank_shift
#print axioms Cloning.Pinching.matching
#print axioms Cloning.Pinching.budget_fill
#print axioms Cloning.Pinching.matched_trace
#print axioms Cloning.Pinching.objective_match
#print axioms Cloning.Pinching.cubic_increases
#print axioms Cloning.Pinching.entry

section
open Cloning.Projection

example {p a b A Q r v : ℝ} (ha : 7/32 ≤ a) (hab : a ≤ b) (hm : a+b = 1/2)
    (hA : 0 ≤ A) (ht : A ≤ inputLimit) (hq : (23013/10000-p)*A ≤ Q)
    (hr : r ≤ charge derivativeData a b) (hv : v ≤ slopeCost)
    (hid : p*10^60 + 4*(10^30*Q) ≤
       derivativeData.d₀*a+derivativeData.d₁*b+r + (p-trialValue)*v) :
    p/4 < 5748897384/10^10 :=
  fromIdentity derivativeData (Or.inl rfl) ha hab hm hA ht hq hr hv hid

example : price finiteData < (trialValue - 3/10^10)*10^60 := finiteMargin

end

#print axioms Cloning.Projection.symmetric
#print axioms Cloning.Projection.translate
#print axioms Cloning.Projection.supporting
#print axioms Cloning.Projection.cross_expansion
#print axioms Cloning.Projection.penalty_expansion
#print axioms Cloning.Projection.gram_expansion
#print axioms Cloning.Projection.gram_nonneg
#print axioms Cloning.Projection.gram_mul
#print axioms Cloning.Projection.net_mul
#print axioms Cloning.Projection.net_pair
#print axioms Cloning.Projection.net_symm
#print axioms Cloning.Projection.block
#print axioms Cloning.Projection.abs_sum
#print axioms Cloning.Projection.trial
#print axioms Cloning.Projection.one_pivot
#print axioms Cloning.Projection.endpoint
#print axioms Cloning.Projection.compare
#print axioms Cloning.Projection.projected
#print axioms Cloning.Projection.signed_decomposition
#print axioms Cloning.Projection.assigned_mass
#print axioms Cloning.Projection.packed_inner
#print axioms Cloning.Game.Triangle.projectionHalf
#print axioms Cloning.Game.Triangle.projectionHalfLimit
#print axioms Cloning.Projection.band
#print axioms Cloning.Projection.byClasses
#print axioms Cloning.Projection.fiveSums
#print axioms Cloning.Projection.derivativeMargin
#print axioms Cloning.Projection.finiteMargin
#print axioms Cloning.Projection.slopeMargin
#print axioms Cloning.Projection.fromIdentity
#print axioms Cloning.Projection.uniformQuadratic
#print axioms Cloning.Projection.uniformFirst
#print axioms Cloning.Projection.evenNorm
#print axioms Cloning.Projection.secondCoeff
#print axioms Cloning.Projection.totalCoeff

section
open Cloning.Product

example : ∃ x : ℝ, Cloning.Product.critical x ∧
    57038075288506/10^14 < (4+Cloning.Product.threshold x)/16 ∧
    (4+Cloning.Product.threshold x)/16 < 57038075288507/10^14 := by
  obtain ⟨x,h⟩ := Cloning.Product.existsCritical
  exact ⟨x,h,Cloning.Product.scoreBounds h⟩

example {x : ℝ} (hx : Cloning.Product.critical x) :
    (257:ℝ)/50 < pairedScore (257/50) x (1/8) :=
  lt_trans (by norm_num : (257:ℝ)/50 < 5147/1000) (pairedGain hx)

end

#print axioms Cloning.Product.existsCritical
#print axioms Cloning.Product.polynomialStrict
#print axioms Cloning.Product.uniqueCritical
#print axioms Cloning.Product.parameterBounds
#print axioms Cloning.Product.thresholdMono
#print axioms Cloning.Product.scoreBounds
#print axioms Cloning.Product.bonusBounds
#print axioms Cloning.Product.criticalEquation
#print axioms Cloning.Product.contact
#print axioms Cloning.Product.contactAmplitude
#print axioms Cloning.Product.omitted
#print axioms Cloning.Product.contactSlope
#print axioms Cloning.Product.labelChoice
#print axioms Cloning.Product.absent
#print axioms Cloning.Product.rough
#print axioms Cloning.Product.boundMean
#print axioms Cloning.Product.otherMean
#print axioms Cloning.Product.cutoff
#print axioms Cloning.Product.labelCoefficient
#print axioms Cloning.Product.productAverage
#print axioms Cloning.Product.interpolate
#print axioms Cloning.Product.noncommutingGap
#print axioms Cloning.Product.twiceRoot
#print axioms Cloning.Product.compatibleBound
#print axioms Cloning.Product.compatible
#print axioms Cloning.Product.pairedGain
#print axioms Cloning.Product.algebraMap
#print axioms Cloning.Product.inverseError
#print axioms Cloning.Product.entryBound
#print axioms Cloning.Product.weight

section
open Cloning.JointInputs

example {x : ℝ} (h : 0 ≤ x) (k : x ≤ 1) : 0 < Cloning.JointInputs.poly x :=
  Cloning.JointInputs.polynomialPositive h k

example :
    let s := 16*(5733955:ℝ)/10^7-4
    0 < overlap (2/45) (18/25) (3/8)+16*meanMass (2/45) (18/25) (3/8)/(s-1)-s :=
  Cloning.JointInputs.lower

end

#print axioms Cloning.JointInputs.errorBound
#print axioms Cloning.JointInputs.squareBound
#print axioms Cloning.JointInputs.polynomialPositive
#print axioms Cloning.JointInputs.den_pos
#print axioms Cloning.JointInputs.parameter
#print axioms Cloning.JointInputs.angle
#print axioms Cloning.JointInputs.loss
#print axioms Cloning.JointInputs.boundLoss
#print axioms Cloning.JointInputs.boundMean
#print axioms Cloning.JointInputs.comparison
#print axioms Cloning.JointInputs.productFactor
#print axioms Cloning.JointInputs.scalarMass
#print axioms Cloning.JointInputs.integratedMass
#print axioms Cloning.JointInputs.rectangle
#print axioms Cloning.JointInputs.vanishing
#print axioms Cloning.JointInputs.normalized
#print axioms Cloning.JointInputs.values
#print axioms Cloning.JointInputs.lower

section
open Cloning.Shifts

example {s μ c : ℝ} (hs : 5 ≤ s) (hm : 0 ≤ μ) (hu : μ ≤ 1) (hc : c ≤ 1) :
    Cloning.Shifts.error s μ c ≤ 7/3*(1-c) := Cloning.Shifts.errorBound hs hm hu hc

example : (1:ℚ)/10000 <
    readScore 647 125 11804356652520907987768016976
      56761046902543496782787833000072965506785427584 := noPenaltyExample.1

example {s u v : ℝ} (hs : 5 ≤ s) (ht : s ≤ 648/125) (hv : v ≤ u)
    (hc : Cloning.Shifts.b s (2/5)*Cloning.Shifts.eps^2 ≤ 2*(s-u)) :
    1/10^42 < s-v := Cloning.Shifts.strictGap hs ht hv hc

end

#print axioms Cloning.Shifts.coefficients
#print axioms Cloning.Shifts.penaltyRatio
#print axioms Cloning.Shifts.errorBound
#print axioms Cloning.Shifts.rootDistance
#print axioms Cloning.Shifts.normLoss
#print axioms Cloning.Shifts.restored
#print axioms Cloning.Shifts.evaluatedRows
#print axioms Cloning.Shifts.fullExample
#print axioms Cloning.Shifts.noPenaltyExample
#print axioms Cloning.Shifts.impossible
#print axioms Cloning.Shifts.squareLt
#print axioms Cloning.Shifts.localPropagation
#print axioms Cloning.Shifts.propagationFirst
#print axioms Cloning.Shifts.propagationLast
#print axioms Cloning.Shifts.strictGap
#print axioms Cloning.Shifts.sineRecurrence
#print axioms Cloning.Shifts.adjacent
#print axioms Cloning.Shifts.firstError
#print axioms Cloning.Shifts.treeStarts
#print axioms Cloning.Shifts.exitEquation
#print axioms Cloning.Shifts.twoExits
#print axioms Cloning.Shifts.exitPairing

/-! The parity threshold and its local implication, as used by another file. -/
section QubitAcceptance

example {l x h : ℝ} (hl : 4 ≤ l) (he : Cloning.Qubit.F l x h = l*(l^2-1))
    (hr : h^2 = Cloning.Qubit.H l x) (hs : (3*l+1+h)*h = 8*(l+1)*x*(1+x)) :
    Cloning.Qubit.P l = 0 ∧ (571538751496186892 : ℝ)/10^18 < (l+5)/16 ∧
      (l+5)/16 < (571538751496186893 : ℝ)/10^18 :=
  Cloning.Qubit.exactScore hl he hr hs

example {l x h y k : ℝ} (hl : 4 ≤ l) (hx : 0 ≤ x) (hh : 0 < h)
    (hr : h^2 = Cloning.Qubit.H l x)
    (hs : (3*l+1+h)*h = 8*(l+1)*x*(1+x)) (hy : 0 ≤ y)
    (hk : k^2 = Cloning.Qubit.H l y) :
    Cloning.Qubit.F l y k ≤ Cloning.Qubit.F l x h :=
  Cloning.Qubit.scalarMaximum hl hx hh hr hs hy hk

example : ((4:ℚ)*10^7+51568000-111)/(16*10^7)=57229930625/10^11 :=
  Cloning.Qubit.twoCapValues.1

end QubitAcceptance

#print axioms Cloning.Qubit.radicand
#print axioms Cloning.Qubit.growthSquare
#print axioms Cloning.Qubit.length
#print axioms Cloning.Qubit.quarticFactor
#print axioms Cloning.Qubit.quarticBound
#print axioms Cloning.Qubit.quarticAt
#print axioms Cloning.Qubit.supportSquare
#print axioms Cloning.Qubit.scalarMaximum
#print axioms Cloning.Qubit.reflectionStep
#print axioms Cloning.Qubit.ceilingPrice
#print axioms Cloning.Qubit.projectionSquares
#print axioms Cloning.Qubit.averageNorm
#print axioms Cloning.Qubit.geometry
#print axioms Cloning.Qubit.geomBound
#print axioms Cloning.Qubit.productBounds
#print axioms Cloning.Qubit.collectCoefficients
#print axioms Cloning.Qubit.collectFirst
#print axioms Cloning.Qubit.secondBound
#print axioms Cloning.Qubit.shiftPoly
#print axioms Cloning.Qubit.strictPoly
#print axioms Cloning.Qubit.polyBracket
#print axioms Cloning.Qubit.doubleRoot
#print axioms Cloning.Qubit.resultantIdentity
#print axioms Cloning.Qubit.eliminate
#print axioms Cloning.Qubit.exactScore
#print axioms Cloning.Qubit.threeSquares
#print axioms Cloning.Qubit.localBound
#print axioms Cloning.Qubit.closeTwoSides
#print axioms Cloning.Qubit.endpointCriterion
#print axioms Cloning.Qubit.twoCapValues

/-! Isolated signs and the equality model under the computational readout hypotheses. -/
section AngleAcceptance
open Cloning.Angles

example {s : ℝ} (hs : Cloning.Root s) (z : Triple) (hz : z ∈ ledger) :
    0 < eval s z := positives hs z hz

example {s : ℝ} (hs : Cloning.Root s) :
    J s + K s = (s+4) * mass s := gain hs

example {s : ℝ} (hs : Cloning.Root s) :
    (146884765573734:ℝ)/10^15 < (J s-K s)/(J s+K s) ∧
    (J s-K s)/(J s+K s) < (146884765573735:ℝ)/10^15 := radius hs

example : ledger.length = 1934 := ledgerLength

end AngleAcceptance

#print axioms Cloning.Angles.bracket
#print axioms Cloning.Angles.floorValid
#print axioms Cloning.Angles.correct
#print axioms Cloning.Angles.check0
#print axioms Cloning.Angles.check1
#print axioms Cloning.Angles.check2
#print axioms Cloning.Angles.check3
#print axioms Cloning.Angles.check4
#print axioms Cloning.Angles.check5
#print axioms Cloning.Angles.check6
#print axioms Cloning.Angles.check7
#print axioms Cloning.Angles.check8
#print axioms Cloning.Angles.check9
#print axioms Cloning.Angles.check10
#print axioms Cloning.Angles.check11
#print axioms Cloning.Angles.check12
#print axioms Cloning.Angles.check13
#print axioms Cloning.Angles.check14
#print axioms Cloning.Angles.check15
#print axioms Cloning.Angles.check16
#print axioms Cloning.Angles.check17
#print axioms Cloning.Angles.check18
#print axioms Cloning.Angles.check19
#print axioms Cloning.Angles.check20
#print axioms Cloning.Angles.check21
#print axioms Cloning.Angles.check22
#print axioms Cloning.Angles.check23
#print axioms Cloning.Angles.check24
#print axioms Cloning.Angles.check25
#print axioms Cloning.Angles.check26
#print axioms Cloning.Angles.check27
#print axioms Cloning.Angles.check28
#print axioms Cloning.Angles.check29
#print axioms Cloning.Angles.check30
#print axioms Cloning.Angles.check31
#print axioms Cloning.Angles.check32
#print axioms Cloning.Angles.check33
#print axioms Cloning.Angles.check34
#print axioms Cloning.Angles.check35
#print axioms Cloning.Angles.check36
#print axioms Cloning.Angles.check37
#print axioms Cloning.Angles.check38
#print axioms Cloning.Angles.check39
#print axioms Cloning.Angles.check40
#print axioms Cloning.Angles.allSigns
#print axioms Cloning.Angles.ledgerLength
#print axioms Cloning.Angles.positives
#print axioms Cloning.Angles.rootIds
#print axioms Cloning.Angles.gain
#print axioms Cloning.Angles.difference
#print axioms Cloning.Angles.total
#print axioms Cloning.Angles.radius
#print axioms Cloning.Angles.reciprocalEdge
#print axioms Cloning.Angles.ratioDefect
#print axioms Cloning.Angles.gramPair
#print axioms Cloning.Angles.polarLoss
#print axioms Cloning.Angles.arcAnticommutator
#print axioms Cloning.Angles.mixedTies
#print axioms Cloning.Angles.commuteOnTies
#print axioms Cloning.Angles.separatePrivateTags
#print axioms Cloning.Angles.rows
#print axioms Cloning.Angles.oppositeError
#print axioms Cloning.Angles.balanceScale

/-! Exact integer comparison and the finite cancellation argument. -/
section MomentAcceptance
open Cloning.Moments Cloning.MomentData

example : (checks && margin (total 0) (total 7) (total 8)) = true :=
  certificate

example {s : ℝ} (hs : Cloning.Root s) :
    95598 / 10^9 < total 7 / (total 0 : ℝ) +
      8*total 8 / ((total 0 : ℝ)*(s-1)) - s/2 :=
  checkedScore hs

example {s b : ℝ} (hs : Cloning.Root s) (hb : -4 ≤ b) :
    ∃ x : List Atom, (∀ z ∈ x, 0 < z.t) ∧
      (∀ (f g : ℕ → ℝ), f 4 = g 4 → ∀ k ≤ 37,
        (plus k x : ℝ)*f k + minus k x*g k =
        (plus k x : ℝ)*g k + minus k x*f k) ∧
      95 / 1000000 <
        (plus 4 x * (total 7 / (total 0 : ℝ) +
          8*total 8 / ((total 0 : ℝ)*(s-1)) - s/2) + minus 4 x*b) /
           (plus 4 x + minus 4 x : ℝ) :=
  simultaneous 37 hs hb

end MomentAcceptance

#print axioms Cloning.Moments.massAppend
#print axioms Cloning.Moments.stepSums
#print axioms Cloning.Moments.cancel
#print axioms Cloning.Moments.positiveScales
#print axioms Cloning.Moments.oneStep
#print axioms Cloning.Moments.massBound
#print axioms Cloning.Moments.scalesExist
#print axioms Cloning.Moments.gain
#print axioms Cloning.Moments.sameData
#print axioms Cloning.Moments.matchedOrders
#print axioms Cloning.MomentData.certificate
#print axioms Cloning.MomentData.scoreBound
#print axioms Cloning.MomentData.checkedScore
#print axioms Cloning.MomentData.simultaneous

/-! Two endpoints, the degree-three witness and the upper residual estimate. -/
section BellWordAcceptance
open Cloning.BellWords

example : 1 < Cloning.BellWords.trial (4 * (57631533 / 10^8)) := Cloning.BellWords.lower

example : 1 + 1/240 < Cloning.BellWords.trial (23/10) := Cloning.BellWords.distance

example {ι : Type*} [Fintype ι] (a x : ι → ℝ) (target square : ℝ)
    (h : target + square = Cloning.BellWords.tracePrice + ∑ i, a i * x i)
    (hs : 0 ≤ square) (hx : ∀ i, |x i| ≤ 1/8)
    (hr : ∑ i, |a i| ≤ Cloning.BellWords.residual) : target < 1 :=
  Cloning.BellWords.upper a x target square h hs hx hr

example {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P B : E →ₗ[ℝ] E)
    (pp : ∀ v, P (P v) = P v) (bb : ∀ v, B (B v) = B v)
    (pbp : ∀ v, P (B (P v)) = (1/16:ℝ) • P v)
    (bpb : ∀ v, B (P (B v)) = (1/16:ℝ) • B v)
    {q : ℝ} (hq : 5/4 < q) (v : E) :
    Cloning.BellWords.shift P B q ((q * Cloning.BellWords.den q)⁻¹ • Cloning.BellWords.numerator P B q v) = v :=
  (Cloning.BellWords.inverse P B pp bb pbp bpb hq v).1

end BellWordAcceptance

#print axioms Cloning.BellWords.den_pos
#print axioms Cloning.BellWords.multiply_left
#print axioms Cloning.BellWords.multiply_right
#print axioms Cloning.BellWords.inverse
#print axioms Cloning.BellWords.lower
#print axioms Cloning.BellWords.distance
#print axioms Cloning.BellWords.cannot_approximate
#print axioms Cloning.BellWords.margin
#print axioms Cloning.BellWords.upper
#print axioms Cloning.BellWords.dimension

/-! Apply the signed trial comparison to the differentiated data. -/
section ReturnSlopeAcceptance
open Cloning.Projection Cloning.ReturnSlope

example {p a b A Q r v : ℝ}
    (ha : 7/32 ≤ a) (hab : a ≤ b) (hm : a+b = 1/2)
    (hA : 0 ≤ A) (ht : A ≤ Cloning.Projection.inputLimit)
    (hq : (23013/10000-p)*A ≤ Q)
    (hr : r ≤ Cloning.Projection.charge Cloning.Projection.derivativeData a b) (htan : r ≤ Cloning.ReturnSlope.chargeT Cloning.Projection.derivativeData a b)
    (hv : |v| ≤ 10^40 * Cloning.Projection.charge Cloning.ReturnSlope.costs a b)
    (hid : p*10^60 + 4*(10^30*Q) ≤
       Cloning.Projection.derivativeData.d₀*a+Cloning.Projection.derivativeData.d₁*b+r + (p-Cloning.Projection.trialValue)*v) :
    p/4 < 574889738306/10^12 :=
  lt_of_le_of_lt
    (Cloning.ReturnSlope.fromSignedIdentity Cloning.Projection.derivativeData (Or.inl rfl) ha hab hm hA ht hq hr htan hv hid)
    Cloning.ReturnSlope.margins.1

example : Cloning.ReturnSlope.adjusted Cloning.Projection.finiteData < 57488973831/10^11 :=
  Cloning.ReturnSlope.margins.2

end ReturnSlopeAcceptance

#print axioms Cloning.ReturnSlope.rate_pos
#print axioms Cloning.ReturnSlope.rate_limit
#print axioms Cloning.ReturnSlope.grouped
#print axioms Cloning.ReturnSlope.tangent
#print axioms Cloning.ReturnSlope.tangentPrice
#print axioms Cloning.ReturnSlope.belowTrial
#print axioms Cloning.ReturnSlope.fromSignedIdentity
#print axioms Cloning.ReturnSlope.primary
#print axioms Cloning.ReturnSlope.finite
#print axioms Cloning.ReturnSlope.margins

/- Checking the numerical consequence and the finite iteration. -/
section GrowthAcceptance

example : Cloning.Growth.target/4 < 57488973830424/10^14 :=
  Cloning.Growth.decimal.2.trans (by norm_num)

example : (Cloning.Growth.target + 1/48^2)/4 < 23/40 :=
  Cloning.Growth.lengths.1

example (P : ℝ → ℝ → Prop) {k r : ℝ}
    (hr : 0 < r) (hk : 1/r ≤ k)
    (step : ∀ x z : ℝ, P x z → r ≤ x → z ≤ 224*k →
       x^2 ≤ 2 ∧ ∃ y w : ℝ, P y w ∧ 0 < y ∧ x^2+x^4/80 ≤ y^2 ∧
         w ≤ z+(4/3)*x) : ¬ P r 0 :=
  Cloning.Growth.iteration P hr hk step

end GrowthAcceptance

#print axioms Cloning.Growth.mass
#print axioms Cloning.Growth.linear
#print axioms Cloning.Growth.debit
#print axioms Cloning.Growth.priceBound
#print axioms Cloning.Growth.value
#print axioms Cloning.Growth.decimal
#print axioms Cloning.Growth.prerequisites
#print axioms Cloning.Growth.lengths
#print axioms Cloning.Growth.costChecks
#print axioms Cloning.Growth.piecewise
#print axioms Cloning.Growth.forcing
#print axioms Cloning.Growth.gainFirst
#print axioms Cloning.Growth.gainSecond
#print axioms Cloning.Growth.rootGain
#print axioms Cloning.Growth.inverseGain
#print axioms Cloning.Growth.iteration

/- The grid penalty, one-magnitude comparison and interval test. -/
section LevelsAcceptance

example {x : ℝ} (hl : 315 ≤ x) (hu : x ≤ 340) :
    0 < Cloning.Levels.curve x := Cloning.Levels.interval hl hu

example {ι : Type*} [Fintype ι] (a z : ι → ℝ) {N B q : ℝ}
    (hn : 0 < N)
    (hid : B-Cloning.Levels.flatPrice*N+q = ∑ i, a i*z i)
    (hq : 0 ≤ q) (ha : ∑ i, |a i| ≤ Cloning.Levels.error)
    (hz : ∀ i, |z i| ≤ N/16) : B < Cloning.Levels.flatS*N :=
  Cloning.Levels.upper a z hn hid hq ha hz

example {r s x y d e g : ℝ} (hr : 0 < r) (ha : 5 ≤ s) (hb : s ≤ 6)
    (hs : 5 < s-32/(r+3)) (hx : s < x) (hg : 0 ≤ g) (hd : 0 ≤ d)
    (hv : d ≤ 3/r) (he : |e| ≤ 3*Cloning.Levels.rowPrice s/(2*r))
    (h : (1+d)*y = x+e+g) : s-32/(r+3) < y :=
  Cloning.Levels.transfer hr ha hb hs hx hg hd hv he h

end LevelsAcceptance

#print axioms Cloning.Levels.logPrice
#print axioms Cloning.Levels.variance
#print axioms Cloning.Levels.roundingBudget
#print axioms Cloning.Levels.envelope
#print axioms Cloning.Levels.oneSided
#print axioms Cloning.Levels.normalized
#print axioms Cloning.Levels.pathMass
#print axioms Cloning.Levels.ceiling
#print axioms Cloning.Levels.missing
#print axioms Cloning.Levels.boundedPrice
#print axioms Cloning.Levels.lowering
#print axioms Cloning.Levels.transfer
#print axioms Cloning.Levels.scale
#print axioms Cloning.Levels.charges
#print axioms Cloning.Levels.upper
#print axioms Cloning.Levels.residuals
#print axioms Cloning.Levels.comparisons
#print axioms Cloning.Levels.interval
#print axioms Cloning.Levels.mesh

/- Displacing accepted inputs and evaluating both signed tables. -/
section IncrementAcceptance
open Cloning.Increments Cloning.Projection

example {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u w z t : I → E) (p : ℝ) (hp : p ≤ trialValue)
    (hq : 0 ≤ variation p u w (fun i => z i - t i)) :
    saving beta trialValue u w z t ≤ variation beta u w z :=
  lower beta u w z t hp hq

example {p v η Q R C : ℝ} (hv : |v| ≤ 11/250) (hh : |η| ≤ slope) (hr : R ≤ Q)
    (h : p+(p-trialValue)*v+(4*Q+C)/10^30 ≤ Cloning.Growth.cost)
    (hF : payment ≤ residual R C v + (p-center)*η) :
    p/4 < 57488973659604/10^14 := by
  have ht := comparison hv hh hr h hF
  linarith only [ht, rounded.2]

end IncrementAcceptance

#print axioms Cloning.Increments.changePrice
#print axioms Cloning.Increments.displace
#print axioms Cloning.Increments.lower
#print axioms Cloning.Increments.keep
#print axioms Cloning.Increments.priced
#print axioms Cloning.Increments.amount
#print axioms Cloning.Increments.signed
#print axioms Cloning.Increments.constants
#print axioms Cloning.Increments.slopeBound
#print axioms Cloning.Increments.negative
#print axioms Cloning.Increments.comparison
#print axioms Cloning.Increments.exactValue
#print axioms Cloning.Increments.rounded
#print axioms Cloning.Increments.gain
#print axioms Cloning.Increments.assembled
#print axioms Cloning.Increments.range

/- The two weighted branches and the array comparison. -/
section WeightAcceptance
open Cloning.SupportWeights

example {s : ℝ} (hs : 2 < s) :
    ∃ (ε : ℝ) (u : Weights), 0 ≤ ε ∧ Valid s (min (one s) (two s)) 0 ε u :=
  envelope hs

example {s d ε : ℝ} {u : Weights} (p : Valid s d 0 ε u)
    {n r g D X Y Z C K : ℝ} (he : 0 ≤ ε) (hd : 0 ≤ D)
    (cell : 4*r + (u.x-u.h-2)*X + (2*u.c+u.h*u.R-4)*Y + (2*u.v-4)*Z - 6*u.ell*C ≤
      u.x*g + 2*u.m*D + s*n)
    (readout : 2*(X+u.R*Y+u.R^2*Z) ≤ g+u.R^2*D)
    (arrayBound : 6*C ≤ 2*D-Z+K/2) (hk : 0 ≤ K) :
    0 ≤ s*(n+g+2*D)-4*r-d*((g+D)+2*(X+Y+Z))+d^2/(d+4)*K := by
  have h := certified p cell readout arrayBound hk
  linarith only [h,mul_nonneg he hd]

end WeightAcceptance

#print axioms Cloning.SupportWeights.kill
#print axioms Cloning.SupportWeights.projection
#print axioms Cloning.SupportWeights.array
#print axioms Cloning.SupportWeights.transposeCost
#print axioms Cloning.SupportWeights.combine
#print axioms Cloning.SupportWeights.crossover
#print axioms Cloning.SupportWeights.sign
#print axioms Cloning.SupportWeights.uniform
#print axioms Cloning.SupportWeights.det
#print axioms Cloning.SupportWeights.same
#print axioms Cloning.SupportWeights.firstCell
#print axioms Cloning.SupportWeights.lastCell
#print axioms Cloning.SupportWeights.mixed
#print axioms Cloning.SupportWeights.collect
#print axioms Cloning.SupportWeights.planeFirst
#print axioms Cloning.SupportWeights.planeSecond
#print axioms Cloning.SupportWeights.cycle
#print axioms Cloning.SupportWeights.blocks
#print axioms Cloning.SupportWeights.certified
#print axioms Cloning.SupportWeights.lowSigns
#print axioms Cloning.SupportWeights.lowValid
#print axioms Cloning.SupportWeights.largeDenom
#print axioms Cloning.SupportWeights.highBounds
#print axioms Cloning.SupportWeights.highValid
#print axioms Cloning.SupportWeights.tradeZero
#print axioms Cloning.SupportWeights.tradeFull
#print axioms Cloning.SupportWeights.envelope

/- Ordered projections, the interval comparison and the cubic signs. -/
section ReadoutAcceptance
open Cloning.Readouts

example {E I J A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] [Fintype J] [Fintype A] [DecidableEq I]
    (P : Measurement I E) (S : Measurement J E)
    (tag : A → I) (M : A → A → ℝ) (C : J → A → A → ℝ) (x : A → E)
    (hp : ∀ j, Positive (fun i k => M i k + C j i k)) :
    0 ≤ form (cut tag M) (fun i => P.atIndex (tag i) (x i)) +
      ∑ j, form (C j) (fun i => S.atIndex j (P.atIndex (tag i) (x i))) :=
  ordered P S tag M C x hp

example {s : ℝ} (hs : Cloning.Root s) (z : Cloning.Angles.Triple)
    (hz : z ∈ ledger) : 0 < Cloning.Angles.eval s z := positives hs z hz

example {s p : ℝ} (hs : Cloning.Root s) (hp : 16*p ≤ 4+51972456728/10^10) :
    p - (s+4)/16 < 12699/10^9 := shortGap hs (allBound hp)

end ReadoutAcceptance

#print axioms Cloning.Readouts.frame
#print axioms Cloning.Readouts.diagonal
#print axioms Cloning.Readouts.lift
#print axioms Cloning.Readouts.sumFixed
#print axioms Cloning.Readouts.formAdd
#print axioms Cloning.Readouts.ordered
#print axioms Cloning.Readouts.freeSum
#print axioms Cloning.Readouts.interval
#print axioms Cloning.Readouts.allBound
#print axioms Cloning.Readouts.shortGap
#print axioms Cloning.Readouts.check0
#print axioms Cloning.Readouts.check1
#print axioms Cloning.Readouts.check2
#print axioms Cloning.Readouts.check3
#print axioms Cloning.Readouts.check4
#print axioms Cloning.Readouts.check5
#print axioms Cloning.Readouts.check6
#print axioms Cloning.Readouts.check7
#print axioms Cloning.Readouts.check8
#print axioms Cloning.Readouts.check9
#print axioms Cloning.Readouts.allSigns
#print axioms Cloning.Readouts.ledgerLength
#print axioms Cloning.Readouts.positives

/-- Sum the two candidate errors on a spectral pair before integrating. -/
example (u v : ℝ) (u₀ : -1 ≤ u) (u₁ : u ≤ 1) (v₀ : -1 ≤ v) (v₁ : v ≤ 1) :
    4 - (Cloning.Parity.orient u + Cloning.Parity.orient v)*(u+v) ≤ 4*(1-u*v) :=
  Cloning.Parity.signChoice u₀ u₁ v₀ v₁

example (p d w : ℝ) (hd : 0 ≤ d) (hw : w < 611/1000)
    (hp : 16*p-4 ≤ (51972456640*(1-w)+51972456728*w)/10^10 - 107107959/10^10*d) :
    p < 57482785434/10^11 :=
  Cloning.Parity.bitScore hd hw hp

#print axioms Cloning.Parity.commuteLeft
#print axioms Cloning.Parity.commuteRight
#print axioms Cloning.Parity.cosineBound
#print axioms Cloning.Parity.compression
#print axioms Cloning.Parity.splitCross
#print axioms Cloning.Parity.cancelBound
#print axioms Cloning.Parity.twoSigns
#print axioms Cloning.Parity.smallMean
#print axioms Cloning.Parity.angleLoss
#print axioms Cloning.Parity.signChoice
#print axioms Cloning.Parity.globalChoice
#print axioms Cloning.Parity.betterBit
#print axioms Cloning.Parity.squaredErrors
#print axioms Cloning.Parity.csPair
#print axioms Cloning.Parity.combineLoss
#print axioms Cloning.Parity.mixedChange
#print axioms Cloning.Parity.endpointChange
#print axioms Cloning.Parity.addChanges
#print axioms Cloning.Parity.parityBound
#print axioms Cloning.Parity.uniformBound
#print axioms Cloning.Parity.atZero
#print axioms Cloning.Parity.mixedShare
#print axioms Cloning.Parity.bitScore
#print axioms Cloning.Parity.defectCeiling

/-- Positive forms, including arbitrary projective blocks, may be retained. -/
example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y : V) :
    2 * ⟪x,y⟫ - ‖y‖^2 ≤ ‖x‖^2 := Cloning.Retained.projected x y

/-- Check the gain in probability units using just the printed rational tables. -/
example : 684/10^10 < Cloning.Increments.point/4 - Cloning.Retained.threshold :=
  Cloning.Retained.improvement

#print axioms Cloning.Retained.projected
#print axioms Cloning.Retained.projectedSum
#print axioms Cloning.Retained.keep
#print axioms Cloning.Retained.atValue
#print axioms Cloning.Retained.tangent
#print axioms Cloning.Retained.signed
#print axioms Cloning.Retained.interpolate
#print axioms Cloning.Retained.twoMasses
#print axioms Cloning.Retained.segment
#print axioms Cloning.Retained.four
#print axioms Cloning.Retained.located
#print axioms Cloning.Retained.parameters
#print axioms Cloning.Retained.numbers
#print axioms Cloning.Retained.improvement
#print axioms Cloning.Retained.startingBand
#print axioms Cloning.Retained.strict
#print axioms Cloning.Retained.assembled

/-- Apply the signed comparison on a finite family of terms. -/
example {I : Type*} [Fintype I] (c m w : I → ℝ) (h : ∀ i, |m i| ≤ w i) :
    (∑ i, c i*m i) ≤ ∑ i, |c i| * w i :=
  Cloning.Short.absPair c m w h

/-- The new bound is strictly smaller, assuming the hypotheses for each proof. -/
example : 38/10^10 < Cloning.Retained.threshold - Cloning.Short.bound :=
  Cloning.Short.constants.2.2.2

#print axioms Cloning.Short.subtract
#print axioms Cloning.Short.remove
#print axioms Cloning.Short.absPair
#print axioms Cloning.Short.cheaper
#print axioms Cloning.Short.constants
#print axioms Cloning.Short.exactSigns
#print axioms Cloning.Short.masses
#print axioms Cloning.Short.both
#print axioms Cloning.Short.row
#print axioms Cloning.Short.assembled

/-- The one-direction estimate also keeps a cost for the opposite error. -/
example {W L m : ℝ} (hm : 0 ≤ m)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1/2 → 4*(W-L)+m/4096 ≤ Cloning.OneWay.cost 0 t) :
    W ≤ L ∧ (W = L → m = 0) :=
  Cloning.OneWay.zeroAndEquality hm h

#print axioms Cloning.OneWay.parameters
#print axioms Cloning.OneWay.cubic
#print axioms Cloning.OneWay.covered
#print axioms Cloning.OneWay.margins
#print axioms Cloning.OneWay.angle
#print axioms Cloning.OneWay.pay
#print axioms Cloning.OneWay.opposite
#print axioms Cloning.OneWay.atHalf
#print axioms Cloning.OneWay.atZero
#print axioms Cloning.OneWay.finish
#print axioms Cloning.OneWay.zeroAndEquality

/-- Two bounds on the changed rows suffice for the second table. -/
example {c o x : ℝ} (hc : c ≤ (1/240 : ℝ)^2*x)
    (ho : o ≤ (9/100 : ℝ)^2*x) :
    c/(1/360)+o/(9/125) ≤ (19/160)*x :=
  Cloning.Routing.separate hc ho

#print axioms Cloning.Routing.endpointConstant
#print axioms Cloning.Routing.cubicParameters
#print axioms Cloning.Routing.conservation
#print axioms Cloning.Routing.polarLoss
#print axioms Cloning.Routing.young
#print axioms Cloning.Routing.perturb
#print axioms Cloning.Routing.cover
#print axioms Cloning.Routing.signed
#print axioms Cloning.Routing.total
#print axioms Cloning.Routing.totalFromLoss
#print axioms Cloning.Routing.polarThreshold
#print axioms Cloning.Routing.separate
#print axioms Cloning.Routing.equalityMass

/-- The loss for the old fourth-label positions is strict at every
relative displacement below one. -/
example {X ell L a : ℝ} (ha : a < 1) (he : ell ≤ a*X)
    (hl : X-ell ≤ 4*L) (hz : L = 0) (hx : 0 ≤ X) : X = 0 :=
  Cloning.Completion.fourthLabel ha he hl hz hx

#print axioms Cloning.Completion.transfer
#print axioms Cloning.Completion.rounding
#print axioms Cloning.Completion.clear
#print axioms Cloning.Completion.projectionDifference
#print axioms Cloning.Completion.recheck
#print axioms Cloning.Completion.cost
#print axioms Cloning.Completion.switch
#print axioms Cloning.Completion.pivot
#print axioms Cloning.Completion.errorPair
#print axioms Cloning.Completion.rowBound
#print axioms Cloning.Completion.netMargin
#print axioms Cloning.Completion.score
#print axioms Cloning.Completion.sharp
#print axioms Cloning.Completion.oldPositions
#print axioms Cloning.Completion.fourthLabel

/-- A rotation on a pair of spaces with a bounded off-diagonal block
has the required lower bound on the diagonal cosine. -/
example {e a b : ℝ} (ha : 0 ≤ a) (hb : b^2 ≤ (2*e/(1+e^2))^2)
    (hc : a^2+b^2=1) : (1-e^2)/(1+e^2) ≤ a :=
  Cloning.Pairs.diagonal ha hb hc

#print axioms Cloning.Pairs.halfAngle
#print axioms Cloning.Pairs.diagonal
#print axioms Cloning.Pairs.subtracted
#print axioms Cloning.Pairs.inverseFactors
#print axioms Cloning.Pairs.eliminate
#print axioms Cloning.Pairs.signedRotation
#print axioms Cloning.Pairs.involution
#print axioms Cloning.Pairs.lowerRealPart
#print axioms Cloning.Pairs.changes
#print axioms Cloning.Pairs.reflection
#print axioms Cloning.Pairs.gramExpansion
#print axioms Cloning.Pairs.matrixWeight
#print axioms Cloning.Pairs.residual
#print axioms Cloning.Pairs.margin
#print axioms Cloning.Pairs.score

/-- A scalar consequence of the two worst error terms. -/
example {h d L : ℝ} (small : 320000000000*d ≤ h)
    (estimate : h/800-400000000*d ≤ L) : 0 ≤ L :=
  Cloning.Cosines.spectral small estimate

#print axioms Cloning.Cosines.Address
#print axioms Cloning.Cosines.phase
#print axioms Cloning.Cosines.ch
#print axioms Cloning.Cosines.first
#print axioms Cloning.Cosines.commute
#print axioms Cloning.Cosines.last
#print axioms Cloning.Cosines.unit
#print axioms Cloning.Cosines.orthogonal
#print axioms Cloning.Cosines.phases
#print axioms Cloning.Cosines.shiftPhase
#print axioms Cloning.Cosines.walsh
#print axioms Cloning.Cosines.walshNorm
#print axioms Cloning.Cosines.walshShift
#print axioms Cloning.Cosines.contraction
#print axioms Cloning.Cosines.privateChange
#print axioms Cloning.Cosines.privateSquares
#print axioms Cloning.Cosines.innerCoefficient
#print axioms Cloning.Cosines.reverseBound
#print axioms Cloning.Cosines.contribution
#print axioms Cloning.Cosines.leakage
#print axioms Cloning.Cosines.weights
#print axioms Cloning.Cosines.factor
#print axioms Cloning.Cosines.crossedSquare
#print axioms Cloning.Cosines.mixedPositive
#print axioms Cloning.Cosines.diagonalEleven
#print axioms Cloning.Cosines.larger
#print axioms Cloning.Cosines.robust
#print axioms Cloning.Cosines.spectral
#print axioms Cloning.Cosines.mismatch
#print axioms Cloning.Cosines.table
#print axioms Cloning.Cosines.passToScore

/-- The problematic qubit channel lies beyond the allowed chord. -/
example {r : ℝ} (hr : r^2 = 7) (hp : 0 < r) : 1 < 4/5+3/(5*r) :=
  Cloning.ReadoutDilation.thresholdExample hr hp

#print axioms Cloning.ReadoutDilation.columnOrthogonal
#print axioms Cloning.ReadoutDilation.columnBound
#print axioms Cloning.ReadoutDilation.equalNorm
#print axioms Cloning.ReadoutDilation.cayleyBound
#print axioms Cloning.ReadoutDilation.blockNorm
#print axioms Cloning.ReadoutDilation.blockContraction
#print axioms Cloning.ReadoutDilation.blockSkew
#print axioms Cloning.ReadoutDilation.blockColumn
#print axioms Cloning.ReadoutDilation.plusBijective
#print axioms Cloning.ReadoutDilation.cayley
#print axioms Cloning.ReadoutDilation.swapU
#print axioms Cloning.ReadoutDilation.swapU_involution
#print axioms Cloning.ReadoutDilation.pair
#print axioms Cloning.ReadoutDilation.inverseIdentity
#print axioms Cloning.ReadoutDilation.reflectionBound
#print axioms Cloning.ReadoutDilation.firstCompression
#print axioms Cloning.ReadoutDilation.secondCompression
#print axioms Cloning.ReadoutDilation.sameOverlap
#print axioms Cloning.ReadoutDilation.spareColumn
#print axioms Cloning.ReadoutDilation.planeBudget
#print axioms Cloning.ReadoutDilation.halfGap
#print axioms Cloning.ReadoutDilation.witnessLimit
#print axioms Cloning.ReadoutDilation.thresholdExample
#print axioms Cloning.ReadoutDilation.countSlots

/-- The same-label estimate also covers signed amplitudes. -/
example (x y : ℝ) : 2*x*y ≤ (1/(1+1*1)+1*0)*x^2 + (1/(1+1*0)+1*1)*y^2 :=
  Cloning.TraceTransfer.matchLabels 1 1 0 x y (by norm_num) (by norm_num) (by norm_num)

#print axioms Cloning.TraceTransfer.resolvent
#print axioms Cloning.TraceTransfer.scalarTrial
#print axioms Cloning.TraceTransfer.auxiliarySquare
#print axioms Cloning.TraceTransfer.upperBranch
#print axioms Cloning.TraceTransfer.capSquare
#print axioms Cloning.TraceTransfer.maxSquare
#print axioms Cloning.TraceTransfer.maxBound
#print axioms Cloning.TraceTransfer.affineSupport
#print axioms Cloning.TraceTransfer.derivativeNumerator
#print axioms Cloning.TraceTransfer.chord
#print axioms Cloning.TraceTransfer.normalization
#print axioms Cloning.TraceTransfer.lower
#print axioms Cloning.TraceTransfer.interval1
#print axioms Cloning.TraceTransfer.interval2
#print axioms Cloning.TraceTransfer.interval3
#print axioms Cloning.TraceTransfer.largeRange
#print axioms Cloning.TraceTransfer.supportConstants
#print axioms Cloning.TraceTransfer.perspective
#print axioms Cloning.TraceTransfer.bracketPositive
#print axioms Cloning.TraceTransfer.boundedQuadratic
#print axioms Cloning.TraceTransfer.smallParameter
#print axioms Cloning.TraceTransfer.unboundedSquare
#print axioms Cloning.TraceTransfer.largeParameter
#print axioms Cloning.TraceTransfer.splitPair
#print axioms Cloning.TraceTransfer.twoCosts
#print axioms Cloning.TraceTransfer.separated
#print axioms Cloning.TraceTransfer.matchingPrice
#print axioms Cloning.TraceTransfer.pay
#print axioms Cloning.TraceTransfer.matchLabels
#print axioms Cloning.TraceTransfer.reversePair
#print axioms Cloning.TraceTransfer.perturbation
#print axioms Cloning.TraceTransfer.productError
#print axioms Cloning.TraceTransfer.totalLoss
#print axioms Cloning.TraceTransfer.balanceLoss
#print axioms Cloning.TraceTransfer.distance

/-- The effect bound holds for every orientation of the testing line. -/
example (x y : ℝ) (h : x^2+y^2=1) :
    1*(1*x^2+2*0*x*y+(1-1)*y^2)-1*y^2 ≤ 1 :=
  Cloning.TraceScalar.planeDet 1 1 0 x y 1 1 1 1 (by norm_num) h
    (by norm_num) (by norm_num) (by norm_num)

#print axioms Cloning.TraceScalar.bounds
#print axioms Cloning.TraceScalar.location
#print axioms Cloning.TraceScalar.parameters
#print axioms Cloning.TraceScalar.cap
#print axioms Cloning.TraceScalar.slope
#print axioms Cloning.TraceScalar.small
#print axioms Cloning.TraceScalar.support
#print axioms Cloning.TraceScalar.comparison
#print axioms Cloning.TraceScalar.allTrials
#print axioms Cloning.TraceScalar.planeTest
#print axioms Cloning.TraceScalar.cubeRoot
#print axioms Cloning.TraceScalar.tangent
#print axioms Cloning.TraceScalar.interpolate
#print axioms Cloning.TraceScalar.planeDet
#print axioms Cloning.TraceScalar.compression

/-- At the cubic root the endpoint prices and both mixed balances agree. -/
example {s : ℝ} (p : Cloning.Root s) :
    let γ := 4/(s-1)
    Cloning.WeightedCycle.Prices s s γ γ ∧
    Cloning.WeightedCycle.Balance s s 1 (γ+γ) :=
  Cloning.WeightedCycle.cubic p

/-- The explicit pair of marginal decoders realizes the optimum on the given table. -/
example {s : ℝ} (p : Cloning.Root s) :
    let t := 2/s
    let c := (s-1-t)/4
    Cloning.ResponseSplit.score t c (1/4) (1/4)
      Cloning.ResponseSplit.endpointVec Cloning.ResponseSplit.endpointVec
      Cloning.ResponseSplit.jointVec
      (fun i j => Cloning.ResponseSplit.jointVec
        (Cloning.ResponseSplit.act i) (Cloning.ResponseSplit.act j))
      = (4+s)/16 :=
  (Cloning.ResponseSplit.uniform (by linarith only [p.lo] : 5 < s)
    p.zero Cloning.ResponseSplit.validDecoder).2

#print axioms Cloning.WeightedCycle.Balance
#print axioms Cloning.WeightedCycle.Balance.product
#print axioms Cloning.WeightedCycle.edge
#print axioms Cloning.WeightedCycle.edge_identity
#print axioms Cloning.WeightedCycle.edge_nonneg
#print axioms Cloning.WeightedCycle.edge_zero
#print axioms Cloning.WeightedCycle.links
#print axioms Cloning.WeightedCycle.strong
#print axioms Cloning.WeightedCycle.active
#print axioms Cloning.WeightedCycle.active_identity
#print axioms Cloning.WeightedCycle.active_nonneg
#print axioms Cloning.WeightedCycle.active_zero
#print axioms Cloning.WeightedCycle.of_determinant
#print axioms Cloning.WeightedCycle.lastSlot
#print axioms Cloning.WeightedCycle.last_coeff
#print axioms Cloning.WeightedCycle.last_identity
#print axioms Cloning.WeightedCycle.last_nonneg
#print axioms Cloning.WeightedCycle.last_zero
#print axioms Cloning.WeightedCycle.Side
#print axioms Cloning.WeightedCycle.Side.remainder
#print axioms Cloning.WeightedCycle.Side.bound
#print axioms Cloning.WeightedCycle.Side.equality
#print axioms Cloning.WeightedCycle.column_le
#print axioms Cloning.WeightedCycle.stack_bound
#print axioms Cloning.WeightedCycle.slot_price
#print axioms Cloning.WeightedCycle.from_columns
#print axioms Cloning.WeightedCycle.Prices
#print axioms Cloning.WeightedCycle.explicit_prices
#print axioms Cloning.WeightedCycle.Prices.endpoint
#print axioms Cloning.WeightedCycle.allowance
#print axioms Cloning.WeightedCycle.allowance_bound
#print axioms Cloning.WeightedCycle.combine
#print axioms Cloning.WeightedCycle.gram
#print axioms Cloning.WeightedCycle.Decoder
#print axioms Cloning.WeightedCycle.Decoder.four
#print axioms Cloning.WeightedCycle.Decoder.score
#print axioms Cloning.WeightedCycle.Ray
#print axioms Cloning.WeightedCycle.ray
#print axioms Cloning.WeightedCycle.Ray.zero
#print axioms Cloning.WeightedCycle.Ray.quotient
#print axioms Cloning.WeightedCycle.test_lower
#print axioms Cloning.WeightedCycle.score_lower
#print axioms Cloning.WeightedCycle.paired
#print axioms Cloning.WeightedCycle.cubic
#print axioms Cloning.WeightedCycle.projection
#print axioms Cloning.WeightedCycle.accepted
#print axioms Cloning.WeightedCycle.tests
#print axioms Cloning.WeightedCycle.uniform
#print axioms Cloning.ResponseSplit.Leg
#print axioms Cloning.ResponseSplit.Marginal
#print axioms Cloning.ResponseSplit.bell
#print axioms Cloning.ResponseSplit.mass
#print axioms Cloning.ResponseSplit.cost
#print axioms Cloning.ResponseSplit.Covers
#print axioms Cloning.ResponseSplit.allocated
#print axioms Cloning.ResponseSplit.weighted
#print axioms Cloning.ResponseSplit.endpoint
#print axioms Cloning.ResponseSplit.pair
#print axioms Cloning.ResponseSplit.rowPrice
#print axioms Cloning.ResponseSplit.part
#print axioms Cloning.ResponseSplit.partGram
#print axioms Cloning.ResponseSplit.summedOutput
#print axioms Cloning.ResponseSplit.halfBound
#print axioms Cloning.ResponseSplit.jointTrace
#print axioms Cloning.ResponseSplit.split_bell
#print axioms Cloning.ResponseSplit.mixed
#print axioms Cloning.ResponseSplit.Symbol
#print axioms Cloning.ResponseSplit.four
#print axioms Cloning.ResponseSplit.pairedHalf
#print axioms Cloning.ResponseSplit.table
#print axioms Cloning.ResponseSplit.tableSplit
#print axioms Cloning.ResponseSplit.g
#print axioms Cloning.ResponseSplit.ell
#print axioms Cloning.ResponseSplit.rowMass
#print axioms Cloning.ResponseSplit.slotPrice
#print axioms Cloning.ResponseSplit.otherPrice
#print axioms Cloning.ResponseSplit.halfAbs
#print axioms Cloning.ResponseSplit.pairedMass
#print axioms Cloning.ResponseSplit.pairedCost
#print axioms Cloning.ResponseSplit.other_le
#print axioms Cloning.ResponseSplit.pairedCovers
#print axioms Cloning.ResponseSplit.totalPrice
#print axioms Cloning.ResponseSplit.pairedBound
#print axioms Cloning.ResponseSplit.totalMass
#print axioms Cloning.ResponseSplit.mass_pos
#print axioms Cloning.ResponseSplit.tableMass
#print axioms Cloning.ResponseSplit.pairedScore
#print axioms Cloning.ResponseSplit.gamma_pos
#print axioms Cloning.ResponseSplit.residual
#print axioms Cloning.ResponseSplit.LocalSpace
#print axioms Cloning.ResponseSplit.JointSpace
#print axioms Cloning.ResponseSplit.localVec
#print axioms Cloning.ResponseSplit.jointVec
#print axioms Cloning.ResponseSplit.residual_eq
#print axioms Cloning.ResponseSplit.localNorm
#print axioms Cloning.ResponseSplit.jointProduct
#print axioms Cloning.ResponseSplit.localTrace
#print axioms Cloning.ResponseSplit.jointMarginals
#print axioms Cloning.ResponseSplit.basis
#print axioms Cloning.ResponseSplit.jointBell
#print axioms Cloning.ResponseSplit.jointAttains
#print axioms Cloning.ResponseSplit.reversedTable
#print axioms Cloning.ResponseSplit.shift
#print axioms Cloning.ResponseSplit.act
#print axioms Cloning.ResponseSplit.act_twice
#print axioms Cloning.ResponseSplit.reversed_shift
#print axioms Cloning.ResponseSplit.reverse_bell
#print axioms Cloning.ResponseSplit.shift_marginal
#print axioms Cloning.ResponseSplit.otherBound
#print axioms Cloning.ResponseSplit.otherAttains
#print axioms Cloning.ResponseSplit.Address
#print axioms Cloning.ResponseSplit.column
#print axioms Cloning.ResponseSplit.tableSymm
#print axioms Cloning.ResponseSplit.central
#print axioms Cloning.ResponseSplit.amount
#print axioms Cloning.ResponseSplit.endpointTest
#print axioms Cloning.ResponseSplit.amount_pos
#print axioms Cloning.ResponseSplit.amount_sum
#print axioms Cloning.ResponseSplit.column_sum
#print axioms Cloning.ResponseSplit.sparse_charge
#print axioms Cloning.ResponseSplit.endpointBound
#print axioms Cloning.ResponseSplit.send
#print axioms Cloning.ResponseSplit.endpointVec
#print axioms Cloning.ResponseSplit.endpointTrace
#print axioms Cloning.ResponseSplit.endpointContract
#print axioms Cloning.ResponseSplit.endpointAttains
#print axioms Cloning.ResponseSplit.score
#print axioms Cloning.ResponseSplit.balance
#print axioms Cloning.ResponseSplit.Valid
#print axioms Cloning.ResponseSplit.fixedState
#print axioms Cloning.ResponseSplit.validDecoder
#print axioms Cloning.ResponseSplit.attained
#print axioms Cloning.ResponseSplit.uniform

/-- The admissible uniform qubit root is unique. -/
example {w : ℝ} (h : Cloning.ReuseValue.Root 2 (1/4) (1/4) (1/4) (1/4) w) :
    w = (5 + Real.sqrt 17)/16 :=
  Cloning.ReuseValue.unique (by constructor <;> norm_num) h Cloning.ReuseValue.qubit_root

open Cloning.ReuseValue in
/-- An arbitrary-dimensional admissible array satisfies the same bound as the rational qutrit example. -/
example {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    {o : Columns E J} (H : Overlap 3 o)
    (hm : 0 < mass (1026/5331) (1512/5331) (1995/5331) (798/5331) o) :
    value 3 (1026/5331) (1512/5331) (1995/5331) (798/5331) o ≤ 2660/5331 :=
  weighted_upper qutrit_root H hm

/-- Every uniform qubit equality tuple uses maximal mixed overlap
and has both endpoint lengths nonzero. -/
example {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    {o : Cloning.ReuseValue.Columns E J} (h : Cloning.ReuseValue.Overlap 2 o)
    (hm : 0 < Cloning.ReuseValue.mass (1/4) (1/4) (1/4) (1/4) o)
    (hv : Cloning.ReuseValue.value 2 (1/4) (1/4) (1/4) (1/4) o =
      (5 + Real.sqrt 17)/16) :
    o.c = 2 ∧ 0 < o.x ∧ 0 < o.y := by
  obtain ⟨hc,hx,hy,_⟩ := Cloning.ReuseValue.weighted_rigidity
    Cloning.ReuseValue.qubit_root h hm hv
  exact ⟨hc,hx,hy⟩

/-- Uniform calibration of the two-dimensional cycle comparison. -/
example {s : ℝ} (hs : 5 < s) (hz : s^3-2*s^2-17*s+2 = 0) :
    let w := (4+s)/16
    let y := 4*w/(1/2-1/4)-6
    let F := y*(4*w/(1/4)-5)/8
    Cloning.ReflectionBounds.scaledBlock 1 3 1 (1/3) y F ∧
      ∀ f : ℝ, Cloning.ReflectionBounds.scaledBlock 1 3 1 (1/3) y f → F ≤ f :=
  Cloning.ReflectionBounds.uniform_cycle hs hz

/-- A direct interval check on the cycle, including exact equality. -/
example : Cloning.ReflectionBounds.scaledBlock 1 3 1 (1/3) 3 (5/3) ∧
    ¬ Cloning.ReflectionBounds.scaledBlock 1 3 1 (1/3) 3 (5/3-1/10^12) := by
  rw [Cloning.ReflectionBounds.cycle_chart (by norm_num : (0:ℝ) < 3),
    Cloning.ReflectionBounds.cycle_chart (by norm_num : (0:ℝ) < 3)]
  norm_num

/-- Every real chart cap in the stated range beats this compression test. -/
example {F : ℝ} (q : Cloning.ReflectionBounds.RealTests 2 F) :
    (30+(2:ℝ))/20 < F ∧ Cloning.ReflectionBounds.compressionTrial (2/8) < F :=
  ⟨q.affine (by norm_num) le_rfl, q.compression_all (by norm_num) (by norm_num)⟩

/- Exact pointwise comparison at a nonzero pair of complementary lengths.
These polynomial signs are evaluated in Lean, without an external cover. -/
open Cloning.ReflectionBounds in
example : EvenBound 2 1 1 1 (8/5) 1 1 ∧ OddBound 2 1 1 1 (8/5) 1 1 := by
  have p : Slots (room 1) (room 1) (gap 1 1) 1 1 := by
    refine ⟨1, 0, 0, 1, ?_⟩
    norm_num [room, gap]
  constructor
  · apply p.from_test (T := 5) (s := 5) (i := 1) (k := 1)
    all_goals norm_num [RankBounds, coeff, mixed, kernel, reuse, test, Cloning.ReflectionBounds.poly, pivotNum,
      mixedNum, chargeNum, common, room, gap, addition, base, width]
  · apply p.odd_at (S := 8) (T := 5)
    all_goals norm_num [OddTests, axisNum, Pairs, clearedRows, Leading, cut,
      gap, share, room, width, denomY, denomZ]

#print axioms Cloning.ReuseValue.gap
#print axioms Cloning.ReuseValue.plane
#print axioms Cloning.ReuseValue.discr
#print axioms Cloning.ReuseValue.peak
#print axioms Cloning.ReuseValue.tracePrice
#print axioms Cloning.ReuseValue.crossPrice
#print axioms Cloning.ReuseValue.Mixed
#print axioms Cloning.ReuseValue.Mixed.dim_pos
#print axioms Cloning.ReuseValue.Mixed.discr_pos
#print axioms Cloning.ReuseValue.Mixed.peak_pos
#print axioms Cloning.ReuseValue.Mixed.trace_eq
#print axioms Cloning.ReuseValue.Mixed.peak_eq
#print axioms Cloning.ReuseValue.Mixed.peak_det
#print axioms Cloning.ReuseValue.Mixed.first_minor
#print axioms Cloning.ReuseValue.Mixed.envelope
#print axioms Cloning.ReuseValue.Balanced
#print axioms Cloning.ReuseValue.Mixed.cross_pos
#print axioms Cloning.ReuseValue.Balanced.ratio
#print axioms Cloning.ReuseValue.pair
#print axioms Cloning.ReuseValue.num
#print axioms Cloning.ReuseValue.block
#print axioms Cloning.ReuseValue.gap_le
#print axioms Cloning.ReuseValue.num_split
#print axioms Cloning.ReuseValue.num_nonneg
#print axioms Cloning.ReuseValue.num_add
#print axioms Cloning.ReuseValue.num_polar
#print axioms Cloning.ReuseValue.adj_pair
#print axioms Cloning.ReuseValue.adj_block
#print axioms Cloning.ReuseValue.shifted
#print axioms Cloning.ReuseValue.schur_identity
#print axioms Cloning.ReuseValue.schur_lower
#print axioms Cloning.ReuseValue.schur_equal
#print axioms Cloning.ReuseValue.Direct
#print axioms Cloning.ReuseValue.Swapped
#print axioms Cloning.ReuseValue.direct_of_contraction
#print axioms Cloning.ReuseValue.swapped_of_insertions
#print axioms Cloning.ReuseValue.Mixed.trace_pos
#print axioms Cloning.ReuseValue.Mixed.direct_charge
#print axioms Cloning.ReuseValue.Mixed.direct_price
#print axioms Cloning.ReuseValue.Mixed.block_bound
#print axioms Cloning.ReuseValue.Mixed.swapped_price
#print axioms Cloning.ReuseValue.Columns
#print axioms Cloning.ReuseValue.Overlap
#print axioms Cloning.ReuseValue.loss
#print axioms Cloning.ReuseValue.endpoint_bound
#print axioms Cloning.ReuseValue.Overlap.cross
#print axioms Cloning.ReuseValue.accounting
#print axioms Cloning.ReuseValue.sharp_upper
#print axioms Cloning.ReuseValue.upper
#print axioms Cloning.ReuseValue.Direct.zero
#print axioms Cloning.ReuseValue.block_zero
#print axioms Cloning.ReuseValue.Weights
#print axioms Cloning.ReuseValue.price
#print axioms Cloning.ReuseValue.Root
#print axioms Cloning.ReuseValue.total
#print axioms Cloning.ReuseValue.mass
#print axioms Cloning.ReuseValue.value
#print axioms Cloning.ReuseValue.slack_identity
#print axioms Cloning.ReuseValue.weighted_upper
#print axioms Cloning.ReuseValue.weighted_equality
#print axioms Cloning.ReuseValue.weighted_rigidity
#print axioms Cloning.ReuseValue.Direction
#print axioms Cloning.ReuseValue.Mixed.direction
#print axioms Cloning.ReuseValue.Direction.projection
#print axioms Cloning.ReuseValue.Direction.swapped
#print axioms Cloning.ReuseValue.Residual
#print axioms Cloning.ReuseValue.axis
#print axioms Cloning.ReuseValue.row
#print axioms Cloning.ReuseValue.row_inner
#print axioms Cloning.ReuseValue.interchanged
#print axioms Cloning.ReuseValue.Direction.rows
#print axioms Cloning.ReuseValue.Direction.cross
#print axioms Cloning.ReuseValue.Direction.witness
#print axioms Cloning.ReuseValue.Direction.overlap
#print axioms Cloning.ReuseValue.Direction.mass_pos
#print axioms Cloning.ReuseValue.Direction.zero
#print axioms Cloning.ReuseValue.weighted_lower
#print axioms Cloning.ReuseValue.scores
#print axioms Cloning.ReuseValue.greatest
#print axioms Cloning.ReuseValue.unique
#print axioms Cloning.ReuseValue.margin
#print axioms Cloning.ReuseValue.coupling
#print axioms Cloning.ReuseValue.crossing
#print axioms Cloning.ReuseValue.coupling_pos
#print axioms Cloning.ReuseValue.Mixed.coupling_eq
#print axioms Cloning.ReuseValue.Mixed.margin_eq
#print axioms Cloning.ReuseValue.balanced_of_crossing
#print axioms Cloning.ReuseValue.mixed_high
#print axioms Cloning.ReuseValue.crossing_high
#print axioms Cloning.ReuseValue.price_nonneg
#print axioms Cloning.ReuseValue.price_high
#print axioms Cloning.ReuseValue.start
#print axioms Cloning.ReuseValue.start_le
#print axioms Cloning.ReuseValue.search
#print axioms Cloning.ReuseValue.crossing_low
#print axioms Cloning.ReuseValue.search_low
#print axioms Cloning.ReuseValue.continuous_search
#print axioms Cloning.ReuseValue.root_exists
#print axioms Cloning.ReuseValue.reuse_value
#print axioms Cloning.ReuseValue.Realizes
#print axioms Cloning.ReuseValue.Realizes.denominator
#print axioms Cloning.ReuseValue.Realizes.numerator
#print axioms Cloning.ReuseValue.Root.positive
#print axioms Cloning.ReuseValue.projected_upper
#print axioms Cloning.ReuseValue.projected_lower
#print axioms Cloning.ReuseValue.qubit_root
#print axioms Cloning.ReuseValue.qubit_uniform
#print axioms Cloning.ReuseValue.qutrit_root
#print axioms Cloning.ReuseValue.qutrit_weighted
#print axioms Cloning.ReflectionBounds.room
#print axioms Cloning.ReflectionBounds.gap
#print axioms Cloning.ReflectionBounds.amplitude
#print axioms Cloning.ReflectionBounds.Slots
#print axioms Cloning.ReflectionBounds.room_amplitude
#print axioms Cloning.ReflectionBounds.gap_amplitude
#print axioms Cloning.ReflectionBounds.Slots.of_complex
#print axioms Cloning.ReflectionBounds.Slots.lengths
#print axioms Cloning.ReflectionBounds.Slots.overlap
#print axioms Cloning.ReflectionBounds.ellipse_identity
#print axioms Cloning.ReflectionBounds.Slots.ellipse
#print axioms Cloning.ReflectionBounds.Slots.joint
#print axioms Cloning.ReflectionBounds.Slots.larger_root
#print axioms Cloning.ReflectionBounds.Slots.cap
#print axioms Cloning.ReflectionBounds.Slots.cap_strict
#print axioms Cloning.ReflectionBounds.Slots.tangent
#print axioms Cloning.ReflectionBounds.Slots.deficit
#print axioms Cloning.ReflectionBounds.Slots.deficit_sq
#print axioms Cloning.ReflectionBounds.Slots.split
#print axioms Cloning.ReflectionBounds.Slots.second_cut
#print axioms Cloning.ReflectionBounds.tip
#print axioms Cloning.ReflectionBounds.reuse
#print axioms Cloning.ReflectionBounds.width
#print axioms Cloning.ReflectionBounds.addition
#print axioms Cloning.ReflectionBounds.base
#print axioms Cloning.ReflectionBounds.width_left
#print axioms Cloning.ReflectionBounds.width_right
#print axioms Cloning.ReflectionBounds.pivot
#print axioms Cloning.ReflectionBounds.cycle_above_reuse
#print axioms Cloning.ReflectionBounds.lower_box_above_reuse
#print axioms Cloning.ReflectionBounds.coeff
#print axioms Cloning.ReflectionBounds.coeff_nonneg
#print axioms Cloning.ReflectionBounds.coeff_mono
#print axioms Cloning.ReflectionBounds.arm
#print axioms Cloning.ReflectionBounds.even
#print axioms Cloning.ReflectionBounds.poly
#print axioms Cloning.ReflectionBounds.poly_identity
#print axioms Cloning.ReflectionBounds.poly_boundary
#print axioms Cloning.ReflectionBounds.Slots.even
#print axioms Cloning.ReflectionBounds.Slots.cleared
#print axioms Cloning.ReflectionBounds.Binary
#print axioms Cloning.ReflectionBounds.binary_iff
#print axioms Cloning.ReflectionBounds.kernel
#print axioms Cloning.ReflectionBounds.mixed
#print axioms Cloning.ReflectionBounds.kernel_pos
#print axioms Cloning.ReflectionBounds.mixed_mono
#print axioms Cloning.ReflectionBounds.ellipse_tip
#print axioms Cloning.ReflectionBounds.rooms_nonneg
#print axioms Cloning.ReflectionBounds.BoundaryTests
#print axioms Cloning.ReflectionBounds.RankBounds
#print axioms Cloning.ReflectionBounds.BoundaryTests.rank
#print axioms Cloning.ReflectionBounds.pivotNum
#print axioms Cloning.ReflectionBounds.chargeNum
#print axioms Cloning.ReflectionBounds.common
#print axioms Cloning.ReflectionBounds.mixedNum
#print axioms Cloning.ReflectionBounds.test
#print axioms Cloning.ReflectionBounds.pivotNum_eq
#print axioms Cloning.ReflectionBounds.chargeNum_eq
#print axioms Cloning.ReflectionBounds.mixedNum_eq
#print axioms Cloning.ReflectionBounds.common_pos
#print axioms Cloning.ReflectionBounds.pivotNum_pos
#print axioms Cloning.ReflectionBounds.EvenBound
#print axioms Cloning.ReflectionBounds.Slots.from_test
#print axioms Cloning.ReflectionBounds.RankBounds.at_boundary
#print axioms Cloning.ReflectionBounds.Cover
#print axioms Cloning.ReflectionBounds.Cover.close
#print axioms Cloning.ReflectionBounds.test_continuous
#print axioms Cloning.ReflectionBounds.BoundaryTests.close
#print axioms Cloning.ReflectionBounds.upperTest
#print axioms Cloning.ReflectionBounds.cut
#print axioms Cloning.ReflectionBounds.leftTest
#print axioms Cloning.ReflectionBounds.rightTest
#print axioms Cloning.ReflectionBounds.cut_nonneg
#print axioms Cloning.ReflectionBounds.Slots.upper
#print axioms Cloning.ReflectionBounds.Slots.lower
#print axioms Cloning.ReflectionBounds.Leading
#print axioms Cloning.ReflectionBounds.Leading.unscale
#print axioms Cloning.ReflectionBounds.form
#print axioms Cloning.ReflectionBounds.form_identity
#print axioms Cloning.ReflectionBounds.form_pos
#print axioms Cloning.ReflectionBounds.opposite
#print axioms Cloning.ReflectionBounds.OppositeTest
#print axioms Cloning.ReflectionBounds.OppositeTest.strict
#print axioms Cloning.ReflectionBounds.opposite_mono
#print axioms Cloning.ReflectionBounds.OppositeBound
#print axioms Cloning.ReflectionBounds.OppositeTest.dominate
#print axioms Cloning.ReflectionBounds.share
#print axioms Cloning.ReflectionBounds.Pairs
#print axioms Cloning.ReflectionBounds.Slots.choose
#print axioms Cloning.ReflectionBounds.denomY
#print axioms Cloning.ReflectionBounds.other
#print axioms Cloning.ReflectionBounds.coupling
#print axioms Cloning.ReflectionBounds.coupling_sq
#print axioms Cloning.ReflectionBounds.clearedRows
#print axioms Cloning.ReflectionBounds.Slots.opposite
#print axioms Cloning.ReflectionBounds.RealTests
#print axioms Cloning.ReflectionBounds.Binary.mono
#print axioms Cloning.ReflectionBounds.RealTests.tip_test
#print axioms Cloning.ReflectionBounds.RealTests.first
#print axioms Cloning.ReflectionBounds.mixed_swap
#print axioms Cloning.ReflectionBounds.addition_swap
#print axioms Cloning.ReflectionBounds.swapped_zero
#print axioms Cloning.ReflectionBounds.RealTests.boundary
#print axioms Cloning.ReflectionBounds.lead
#print axioms Cloning.ReflectionBounds.determinant
#print axioms Cloning.ReflectionBounds.LowerTest
#print axioms Cloning.ReflectionBounds.scaledTest
#print axioms Cloning.ReflectionBounds.scaledBlock
#print axioms Cloning.ReflectionBounds.RealTests.block
#print axioms Cloning.ReflectionBounds.RealTests.scaled
#print axioms Cloning.ReflectionBounds.RealTests.cycle
#print axioms Cloning.ReflectionBounds.RealTests.above_reuse
#print axioms Cloning.ReflectionBounds.RealTests.second_gate
#print axioms Cloning.ReflectionBounds.RealTests.affine
#print axioms Cloning.ReflectionBounds.cycle_binary
#print axioms Cloning.ReflectionBounds.cycle_chart
#print axioms Cloning.ReflectionBounds.uniform_cycle
#print axioms Cloning.ReflectionBounds.compressionTrial
#print axioms Cloning.ReflectionBounds.compressionValue
#print axioms Cloning.ReflectionBounds.compression_strict
#print axioms Cloning.ReflectionBounds.RealTests.compression
#print axioms Cloning.ReflectionBounds.RealTests.compression_all
#print axioms Cloning.ReflectionBounds.denomZ
#print axioms Cloning.ReflectionBounds.smaller
#print axioms Cloning.ReflectionBounds.axis
#print axioms Cloning.ReflectionBounds.axisNum
#print axioms Cloning.ReflectionBounds.axis_strict
#print axioms Cloning.ReflectionBounds.OddTests
#print axioms Cloning.ReflectionBounds.OddBound
#print axioms Cloning.ReflectionBounds.Slots.odd_at
#print axioms Cloning.ReflectionBounds.OddSigns
#print axioms Cloning.ReflectionBounds.Slots.odd
#print axioms Cloning.ReflectionBounds.quad
#print axioms Cloning.ReflectionBounds.EvenBound.complex
#print axioms Cloning.ReflectionBounds.OppositeBound.complex
#print axioms Cloning.ReflectionBounds.Slots.boundary_sum
#print axioms Cloning.ReflectionBounds.Slots.full_length
#print axioms Cloning.ReflectionBounds.Slots.demand
#print axioms Cloning.ReflectionBounds.EvenSigns
#print axioms Cloning.ReflectionBounds.Touch
#print axioms Cloning.ReflectionBounds.Slots.touch_tip
#print axioms Cloning.ReflectionBounds.Slots.rigidity
#print axioms Cloning.ReflectionBounds.Slots.transfer
#print axioms Cloning.ReflectionBounds.slopeCap
#print axioms Cloning.ReflectionBounds.RealTests.slope_cap
#print axioms Cloning.ReflectionBounds.omegaCap
#print axioms Cloning.ReflectionBounds.omega_small
#print axioms Cloning.ReflectionBounds.omega_line
#print axioms Cloning.ReflectionBounds.slope_short
#print axioms Cloning.ReflectionBounds.slope_obstruction
#print axioms Cloning.ReflectionBounds.slopeL
#print axioms Cloning.ReflectionBounds.slope_sign
#print axioms Cloning.ReflectionBounds.projection
#print axioms Cloning.ReflectionBounds.projection_omega
#print axioms Cloning.ReflectionBounds.projection_slope


/-- The sharper window and the three comparisons at their exact integers. -/
example : Cloning.SignedTrial.test.Valid ∧
    Cloning.SignedTrial.rate.Below Cloning.SignedTrial.band 1 :=
  ⟨Cloning.SignedTrial.valid, Cloning.SignedTrial.rateSigns⟩

/- Approaching the game value does not assume the supremum is attained. -/
open Filter Topology in
example : ∃ s : ℕ → Cloning.SignedGame.Sample,
    Tendsto (fun n => (s n).energy) atTop (𝓝 Cloning.SignedGame.value) :=
  Cloning.SignedGame.maximizing

/-- Compare the new cutoff with the interval from the cubic strategy. -/
example {s : ℝ} (hs : Cloning.Root s) :
    Cloning.SignedTrial.bound - (s+4)/16 < 7450261544110678/10^20 :=
  Cloning.SignedTrial.width hs

#print axioms Cloning.SignedLimits.Tests
#print axioms Cloning.SignedLimits.StateCap
#print axioms Cloning.SignedLimits.TupleCap
#print axioms Cloning.SignedLimits.residual
#print axioms Cloning.SignedLimits.caps
#print axioms Cloning.SignedLimits.probe
#print axioms Cloning.SignedLimits.average
#print axioms Cloning.SignedLimits.trial
#print axioms Cloning.SignedGame.Space
#print axioms Cloning.SignedGame.act
#print axioms Cloning.SignedGame.realPart
#print axioms Cloning.SignedGame.projects
#print axioms Cloning.SignedGame.column
#print axioms Cloning.SignedGame.columns
#print axioms Cloning.SignedGame.decompose
#print axioms Cloning.SignedGame.pure
#print axioms Cloning.SignedGame.questions
#print axioms Cloning.SignedGame.tests
#print axioms Cloning.SignedGame.scoreSum
#print axioms Cloning.SignedGame.stateIff
#print axioms Cloning.SignedGame.Eligible
#print axioms Cloning.SignedGame.transfer
#print axioms Cloning.SignedGame.value
#print axioms Cloning.SignedGame.positive
#print axioms Cloning.SignedGame.optimal
#print axioms Cloning.SignedGame.Sample
#print axioms Cloning.SignedGame.Sample.energy
#print axioms Cloning.SignedGame.Sample.upper
#print axioms Cloning.SignedGame.approach
#print axioms Cloning.SignedGame.maximizing
#print axioms Cloning.SignedGame.Sample.estimate
#print axioms Cloning.SignedGame.limitingTrial
#print axioms Cloning.SignedMass.squares
#print axioms Cloning.SignedMass.translated
#print axioms Cloning.SignedMass.bell
#print axioms Cloning.SignedMass.compressed
#print axioms Cloning.SignedMass.bellCompression
#print axioms Cloning.SignedMass.constraint
#print axioms Cloning.SignedMass.upper
#print axioms Cloning.SignedMass.stronger
#print axioms Cloning.SignedMass.shifted
#print axioms Cloning.SignedRows.Kind
#print axioms Cloning.SignedRows.Matches
#print axioms Cloning.SignedRows.term
#print axioms Cloning.SignedRows.cost
#print axioms Cloning.SignedRows.absMul
#print axioms Cloning.SignedRows.oneTerm
#print axioms Cloning.SignedRows.totals
#print axioms Cloning.SignedRows.collect
#print axioms Cloning.SignedRows.Table
#print axioms Cloning.SignedRows.Table.value
#print axioms Cloning.SignedRows.Table.records
#print axioms Cloning.SignedRows.Window
#print axioms Cloning.SignedRows.Window.Contains
#print axioms Cloning.SignedRows.Balances
#print axioms Cloning.SignedRows.Window.Valid
#print axioms Cloning.SignedRows.Table.Below
#print axioms Cloning.SignedRows.Table.Below.interval
#print axioms Cloning.SignedRows.Table.Below.sum
#print axioms Cloning.SignedRows.Certificate
#print axioms Cloning.SignedRows.Certificate.Valid
#print axioms Cloning.SignedRows.Certificate.Valid.exclude
#print axioms Cloning.SignedRows.evaluate
#print axioms Cloning.SignedRows.combine
#print axioms Cloning.SignedRows.combine_eval
#print axioms Cloning.SignedRows.cancel
#print axioms Cloning.SignedRows.square
#print axioms Cloning.SignedRows.quadratic
#print axioms Cloning.SignedRows.expand
#print axioms Cloning.SignedRows.gram
#print axioms Cloning.SignedRows.average
#print axioms Cloning.SignedRows.closed
#print axioms Cloning.SignedRows.Expansion
#print axioms Cloning.SignedRows.Expansion.correction
#print axioms Cloning.SignedRows.Expansion.fixed
#print axioms Cloning.SignedRows.Expansion.slope
#print axioms Cloning.SignedRows.Expansion.atTrial
#print axioms Cloning.SignedRows.Expansion.Input
#print axioms Cloning.SignedRows.Expansion.corrected
#print axioms Cloning.SignedRows.Balances.range
#print axioms Cloning.SignedRows.Balances.quadratic
#print axioms Cloning.SignedRows.original
#print axioms Cloning.SignedRows.Comparison
#print axioms Cloning.SignedRows.Certificate.Valid.strict
#print axioms Cloning.SignedRows.offset
#print axioms Cloning.SignedRows.RateComparison
#print axioms Cloning.SignedRows.strictRate
#print axioms Cloning.SignedModel.Rule
#print axioms Cloning.SignedModel.Rule.vanishes
#print axioms Cloning.SignedModel.Source
#print axioms Cloning.SignedModel.Source.input
#print axioms Cloning.SignedModel.Witness
#print axioms Cloning.SignedModel.Witness.comparison
#print axioms Cloning.SignedTrial.bound
#print axioms Cloning.SignedTrial.h
#print axioms Cloning.SignedTrial.band
#print axioms Cloning.SignedTrial.near
#print axioms Cloning.SignedTrial.far
#print axioms Cloning.SignedTrial.rate
#print axioms Cloning.SignedTrial.test
#print axioms Cloning.SignedTrial.parameters
#print axioms Cloning.SignedTrial.window
#print axioms Cloning.SignedTrial.nearSigns
#print axioms Cloning.SignedTrial.farSigns
#print axioms Cloning.SignedTrial.rateSigns
#print axioms Cloning.SignedTrial.valid
#print axioms Cloning.SignedTrial.width
#print axioms Cloning.SignedTrial.strict
#print axioms Cloning.SignedTrial.single
#print axioms Cloning.SignedTrial.interval
#print axioms Cloning.SignedTrial.fromGame

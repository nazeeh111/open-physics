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

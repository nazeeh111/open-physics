import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Finite parts of "Low Wilson transfer levels from a common initial state".
The thermal transfer construction, analytic interpolation, spatial summation by parts,
and identification of any limiting theory are outside this formalization.
-/
namespace DiagonalColumns

/-- The two normal displacements leave just the requested spatial shift. -/
theorem diagonalSteps (x t a : ℝ) :
    (x+a)+a = x+2*a ∧ (t+a)-a = t ∧
    (x+a)+(t+a) = x+t+2*a ∧ (x+a)-(t+a) = x-t := by
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- A discarded empty width is bounded independently of the mesh size. -/
theorem shaveHalf (k N w : ℝ) (hk : 0 < k) (hl : N/(2*k) ≤ w)
    (hu : w < N/(2*k)+1) : 0 ≤ k*w-N/2 ∧ k*w-N/2 < k := by
  have hd : 0 < 2*k := by positivity
  have h := (div_le_iff₀ hd).mp hl
  have h' := (lt_div_iff₀ hd).mp (show w-1 < N/(2*k) by linarith)
  constructor <;> linarith

theorem freeHeat (N m w : ℝ) (h : m*w ≤ N/4) :
    N/4 ≤ N/2-m*w := by
  linarith

/-- Exponents of Schatten Hölder for the retained unmarked gaps. -/
theorem gapReciprocals {ι : Type*} (S : Finset ι) (b : ι → ℝ) (L : ℝ)
    (h : ∑ i ∈ S, b i = L) (hL : L ≠ 0) :
    ∑ i ∈ S, b i/L = 1 := by
  rw [← Finset.sum_div, h, div_self hL]

theorem swappedPair (x y u v a : ℝ) (hx : a ≤ |x|)
    (hs : |x+y| < a) (he : u-v = x-y) :
    a/2 < |u| ∨ a/2 < |v| := by
  have hb : 2*|x| ≤ |x+y|+|u|+|v| := by
    have h1 := abs_add_le (x+y) (u-v)
    have h2 := abs_add_le u (-v)
    rw [← sub_eq_add_neg, abs_neg] at h2
    rw [show x+y+(u-v)=2*x by linarith, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)] at h1
    linarith
  by_cases h : a/2 < |u|
  · exact Or.inl h
  exact Or.inr (by linarith)

theorem phaseMargin (B d R H : ℝ) (hd : 0 < d) (hb : 0 < B) (hh : 0 < H)
    (h : B+1/d ≤ R) : B/(H*R) ≤ 1/H ∧ (1/d)/(H*R) ≤ 1/H := by
  have hr := (show 0 < B+1/d by positivity).trans_le h
  have hi : 0 < 1/d := by positivity
  constructor <;> rw [div_le_div_iff₀ (by positivity) hh] <;>
    nlinarith [mul_le_mul_of_nonneg_left h hh.le]

theorem componentDeficit (b : ℝ) (hb : 4 ≤ b) :
    b/4 ≤ b/2-1 := by
  linarith

/-- Counting the imposed labels with their multiplicity four. -/
theorem activeDeficit {ι : Type*} (S : Finset ι) (b a : ι → ℝ) (s r : ℝ)
    (hb : ∀ i ∈ S, 2 ≤ b i)
    (ha : ∀ i ∈ S, a i = 0 ∨ (4 ≤ b i ∧ a i ≤ b i))
    (hslots : ∑ i ∈ S, b i = 4*s)
    (hactive : ∑ i ∈ S, a i = 4*r) :
    (S.card : ℝ) ≤ 2*s-r := by
  have h : ∀ i ∈ S, 4+a i ≤ 2*b i := by
    intro i hi
    rcases ha i hi with h | ⟨h1,h2⟩
    · linarith [hb i hi]
    · linarith
  have hh := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    hslots, hactive] at hh
  linarith

/-- The leave-one-coordinate form of the finite convolution count. -/
theorem omittedProducts {ι : Type*} [DecidableEq ι] (S : Finset ι) (z : ι → ℝ)
    (hS : S.Nonempty) (hz : ∀ j ∈ S, 0 < z j) :
    ∏ i ∈ S, (∏ j ∈ S.erase i, z j) = (∏ j ∈ S, z j)^(S.card-1) := by
  let P := ∏ j ∈ S, z j
  have hp : P ≠ 0 := (Finset.prod_pos hz).ne'
  have h : ∀ i ∈ S, ∏ j ∈ S.erase i, z j = P / z i := by
    intro i hi
    exact (eq_div_iff (hz i hi).ne').mpr (Finset.prod_erase_mul S z hi)
  rw [Finset.prod_congr rfl h, Finset.prod_div_distrib, Finset.prod_const]
  change P^S.card / P = P^(S.card-1)
  rw [div_eq_iff hp, ← pow_succ, Nat.sub_add_cancel (Finset.card_pos.mpr hS)]

/-- Weighted arithmetic-geometric mean after every deletion map is bounded by M.
For the zero-sum constraint each omitted coordinate is determined by the others. -/
theorem projectedHolder {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (f : ι → κ → ℝ) (w : κ → ℝ) (M : ℝ)
    (hn : ∀ i ∈ S, ∀ j ∈ T, 0 ≤ f i j)
    (hw : ∀ j ∈ T, 0 ≤ w j) (ht : ∑ j ∈ T, w j = 1)
    (h : ∀ j ∈ T, ∑ i ∈ S, f i j ≤ M) :
    ∑ i ∈ S, (∏ j ∈ T, f i j ^ w j) ≤ M := by
  have h1 : ∀ i ∈ S, (∏ j ∈ T, f i j ^ w j) ≤ ∑ j ∈ T, w j * f i j := by
    intro i hi
    exact Real.geom_mean_le_arith_mean_weighted T w (f i) hw ht (hn i hi)
  apply le_trans (Finset.sum_le_sum h1)
  rw [Finset.sum_comm]
  have h2 : ∀ j ∈ T, (∑ i ∈ S, w j*f i j) ≤ w j*M := by
    intro j hj
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h j hj) (hw j hj)
  apply le_trans (Finset.sum_le_sum h2)
  rw [← Finset.sum_mul, ht, one_mul]

theorem volumePowers (s H : ℕ) : (H^(2*s)*H^s)^3 = H^(9*s) := by
  rw [← pow_add, ← pow_mul, show (2*s+s)*3 = 9*s by ring]

theorem lowProbability (B L δ : ℝ) (h : B ≤ 3*δ*L/8) :
    Real.exp (B-3*L*δ/4) ≤ Real.exp (-3*L*δ/8) := by
  rw [Real.exp_le_exp]
  linarith

/-- The individual rank is taken before the weighted sum. -/
theorem weightedRank {ι : Type*} (S : Finset ι) (w x r q : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hx : ∀ i ∈ S, 0 ≤ x i)
    (hr : ∀ i ∈ S, 0 ≤ r i) (hq : ∀ i ∈ S, 0 ≤ q i)
    (h : ∀ i ∈ S, (x i)^2 ≤ r i * q i) :
    (∑ i ∈ S, w i * x i)^2 ≤ (∑ i ∈ S, w i * r i) * (∑ i ∈ S, w i * q i) := by
  let u i := Real.sqrt (w i * r i)
  let v i := Real.sqrt (w i * q i)
  have hu : ∀ i ∈ S, (u i)^2 = w i * r i := fun i hi =>
    Real.sq_sqrt (mul_nonneg (hw i hi) (hr i hi))
  have hv : ∀ i ∈ S, (v i)^2 = w i * q i := fun i hi =>
    Real.sq_sqrt (mul_nonneg (hw i hi) (hq i hi))
  have h1 : ∀ i ∈ S, w i * x i ≤ u i * v i := by
    intro i hi
    have hn : 0 ≤ u i * v i := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hs : (w i * x i)^2 ≤ (u i * v i)^2 := by
      rw [mul_pow, mul_pow, hu i hi, hv i hi]
      nlinarith [mul_le_mul_of_nonneg_left (h i hi) (sq_nonneg (w i))]
    exact le_of_sq_le_sq hs hn
  have hn : 0 ≤ ∑ i ∈ S, w i * x i :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (hx i hi))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq S u v
  rw [Finset.sum_congr rfl hu, Finset.sum_congr rfl hv] at h2
  exact (pow_le_pow_left₀ hn (Finset.sum_le_sum h1) 2).trans h2

/-- Quantitative trace clipping after removal of the large initial energies. -/
theorem clipMass (c K left high small : ℝ) (h : c*K ≤ left+high+small)
    (hh : high ≤ c*K/4) (hs : small ≤ c*K/4) :
    c*K/2 ≤ left := by
  linarith

theorem rankFactor (c K C z n : ℝ) (hk : 0 < K) (hc : 0 < C) (hz : 0 < z)
    (h : (c*K/2)^2 ≤ n * (C*K*z^3)) :
    c^2*K/(4*C*z^3) ≤ n := by
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hk
  linarith

/-- The trivial invariant count suffices on the large-trace branch. -/
theorem vacuumBranch (B L a : ℝ) (s : ℕ) (hL : 0 < L) (ha : 0 < a)
    (hs : 1 ≤ s) (h : a*L ≤ B) :
    L^(s-1) / (1+B^s/L) ≤ 1/a^s := by
  have hb := (mul_pos ha hL).trans_le h
  have hh := pow_le_pow_left₀ (mul_pos ha hL).le h s
  rw [mul_pow] at hh
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hd : L^(s-1)*a^s ≤ B^s/L := by
    rw [le_div_iff₀ hL, mul_comm (L^(s-1)), mul_assoc, ← pow_succ, Nat.sub_add_cancel hs]
    exact hh
  linarith

theorem energyMargin (s m g : ℝ) (h : 2*s*m < g) :
    ∃ b δ : ℝ, s*m < b ∧ 0 < δ ∧ b+δ < g/2 := by
  exact ⟨(g+2*s*m)/4, (g-2*s*m)/8, by linarith, by linarith, by linarith⟩

theorem transferRatio (h b g : ℝ) (hh : 0 < h) (hg : 2*b < g) :
    0 < Real.exp (-2*h*b) - Real.exp (-h*g) := by
  rw [sub_pos, Real.exp_lt_exp]
  nlinarith [mul_lt_mul_of_pos_left hg hh]

/-- Positive mass in an interval after comparing two fixed heat times.
Negative differences are included in the lower tail. -/
theorem signedHeatComparison (t T a x : ℝ) (ht : t ≤ T) (hx : x ≤ a) :
    Real.exp (-t*x) ≤ Real.exp ((T-t)*a) * Real.exp (-T*x) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht)]

theorem heatInterval (bound short low mid high : ℝ)
    (hs : bound ≤ short) (h : short ≤ low + mid + high)
    (hl : low ≤ bound/4) (hh : high ≤ bound/4) :
    bound/2 ≤ mid := by
  linarith

/-- A mean normalized rank lower bound forces positive Gibbs probability. -/
theorem commonInput (m p c : ℝ) (hm : c ≤ m) (hu : m ≤ p+c/2) :
    c/2 ≤ p := by linarith

theorem supportThreshold (δ g s m : ℝ) (hs : 0 < s)
    (h : m < (g/2-δ)/s) :
    ∃ b : ℝ, s*m < b ∧ 2*(b+δ) < g := by
  have hh := (lt_div_iff₀ hs).mp h
  exact ⟨(s*m+(g/2-δ))/2, by linarith, by linarith⟩

/-- Only one third of the positive thermal exponent is needed for the two walls. -/
theorem stripDamping (R r : ℝ) :
    Real.exp (r/(6*r)) / Real.exp (R/(6*r)) =
       Real.exp (-(R-r)/(6*r)) := by
  rw [← Real.exp_sub, ← sub_div]
  ring_nf

end DiagonalColumns

#print axioms DiagonalColumns.diagonalSteps
#print axioms DiagonalColumns.shaveHalf
#print axioms DiagonalColumns.freeHeat
#print axioms DiagonalColumns.gapReciprocals
#print axioms DiagonalColumns.swappedPair
#print axioms DiagonalColumns.phaseMargin
#print axioms DiagonalColumns.componentDeficit
#print axioms DiagonalColumns.activeDeficit
#print axioms DiagonalColumns.omittedProducts
#print axioms DiagonalColumns.projectedHolder
#print axioms DiagonalColumns.volumePowers
#print axioms DiagonalColumns.lowProbability
#print axioms DiagonalColumns.weightedRank
#print axioms DiagonalColumns.clipMass
#print axioms DiagonalColumns.rankFactor
#print axioms DiagonalColumns.vacuumBranch
#print axioms DiagonalColumns.energyMargin
#print axioms DiagonalColumns.transferRatio
#print axioms DiagonalColumns.signedHeatComparison
#print axioms DiagonalColumns.heatInterval
#print axioms DiagonalColumns.commonInput
#print axioms DiagonalColumns.supportThreshold
#print axioms DiagonalColumns.stripDamping

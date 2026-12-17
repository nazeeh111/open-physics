import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Finite steps in "The mass threshold from stationary Wilson measurements at fixed momentum".
The transfer estimates and the existence and identification of continuum limits are outside
this file. The following declarations verify geometric and scalar steps in the analytic proofs.
-/
namespace StationaryBand

/-- Corollary 1.2 after the comparison has supplied the threshold inequality. -/
theorem massFromCount (s m q g : ℝ) (hs : 0 < s) (hm : 0 ≤ m)
    (hg : 0 ≤ g) (h : g ≤ Real.sqrt ((s*m)^2 + q^2)) :
    Real.sqrt (g^2 - q^2) / s ≤ m := by
  rw [div_le_iff₀ hs, mul_comm, Real.sqrt_le_iff]
  exact ⟨mul_nonneg hs.le hm, by linarith [(Real.le_sqrt hg
    (by positivity : 0 ≤ (s*m)^2 + q^2)).mp h]⟩

/-- A strict scalar margin permits a detector of positive transverse radius. -/
theorem bandSlack (s m q g : ℝ) (hs : 0 < s)
    (h : Real.sqrt ((s*m)^2 + q^2) < g) :
    ∃ b : ℝ, 0 < b ∧ m^2 + (q/s)^2 < b^2 ∧ s*b < g := by
  let r := Real.sqrt (m^2 + (q/s)^2)
  have h0 : 0 < g := lt_of_le_of_lt (Real.sqrt_nonneg _) h
  have h1 : r < g/s := by
    apply (Real.sqrt_lt' (div_pos h0 hs)).mpr
    have h2 := Real.lt_sq_of_sqrt_lt h
    rw [div_pow, div_pow, ← lt_sub_iff_add_lt, ← sub_div]
    rw [lt_div_iff₀ (by positivity : 0 < s^2)]
    nlinarith
  have h2 : 0 ≤ r := Real.sqrt_nonneg _
  refine ⟨(r+g/s)/2, by linarith, ?_, ?_⟩
  · exact (Real.sqrt_lt (by positivity) (by linarith)).mp
      (show r < (r+g/s)/2 by linarith)
  · rw [mul_comm, ← lt_div_iff₀ hs]
    linarith

/-- The residual radius in the orthogonal plane of a regular polygon is positive. -/
theorem transverseRadius (s q r : ℝ) (hs : 0 < s) (hq : 0 ≤ q) (hr : q/s < r) :
    ∃ a : ℝ, 0 < a ∧ a^2 + (q/s)^2 = r^2 := by
  have h : 0 < r^2 - (q/s)^2 := by
    have hn := div_nonneg hq hs.le
    nlinarith [mul_pos (sub_pos.mpr hr) (show 0 < r + q/s by linarith)]
  exact ⟨_, Real.sqrt_pos.mpr h, by rw [Real.sq_sqrt h.le]; ring⟩

/-- The triangle inequality for the exact relativistic dispersion, in any normed momentum space. -/
theorem dispersion {ι V : Type*} [NormedAddCommGroup V] (S : Finset ι) (p : ι → V) (m : ℝ) :
    Real.sqrt (((S.card : ℝ)*m)^2 + ‖∑ i ∈ S, p i‖^2) ≤
      ∑ i ∈ S, Real.sqrt (m^2 + ‖p i‖^2) := by
  let f := fun i => (WithLp.equiv 2 (ℝ × V)).symm (m,p i)
  have hv : (∑ i ∈ S, f i).fst = (S.card : ℝ)*m ∧
      (∑ i ∈ S, f i).snd = ∑ i ∈ S, p i := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, WithLp.add_fst, WithLp.add_snd, ih.1, ih.2,
        Finset.card_insert_of_not_mem ha, Nat.cast_add, Nat.cast_one]
      exact ⟨show m + (s.card : ℝ)*m = _ by ring, rfl⟩
  have h := norm_sum_le S f
  rw [WithLp.prod_norm_eq_of_L2, hv.1, hv.2, Real.norm_eq_abs, sq_abs] at h
  simpa only [WithLp.prod_norm_eq_of_L2, f, WithLp.equiv_symm_fst, WithLp.equiv_symm_snd,
    Real.norm_eq_abs, sq_abs] using h

/-- Convexity for every integer order, including odd orders, in the Bernoulli argument. -/
theorem exchangeableSlots {ι : Type*} (S : Finset ι) (w x : ι → ℝ) (s : ℕ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (ht : ∑ i ∈ S, w i = 1) (hx : ∀ i ∈ S, 0 ≤ x i) :
    (∑ i ∈ S, w i * x i)^s ≤ ∑ i ∈ S, w i * (x i)^s := by
  have h := (convexOn_pow (𝕜 := ℝ) s).map_sum_le (p := x) hw ht hx
  simpa only [smul_eq_mul] using h

/-- Repeated-index samples can account for at most their own probability. -/
theorem sampleWithoutReplacement (p u v c : ℝ) (s : ℕ) (hu : 0 ≤ u) (hc : 0 ≤ c)
    (hp : p^s ≤ (1-c)*u + c*v) (hv : v ≤ 1) : p^s - c ≤ u := by
  nlinarith [mul_nonneg hc hu, mul_le_mul_of_nonneg_left hv hc]

/-- The determinant from scaling a Fourier window cancels the nested-cube volume. -/
theorem cubeMass (M a c d v : ℝ) (hM : 0 < M) (h : c*(a/M)^3 ≤ v) (hd : 0 ≤ d) :
    d*c*a^3 ≤ d*M^3*v := by
  have hm := mul_le_mul_of_nonneg_left h (mul_nonneg hd (pow_nonneg hM.le 3))
  rw [show d*M^3*(c*(a/M)^3) = d*c*a^3 by field_simp; ring] at hm
  exact hm

/-- The middle heat difference is everywhere nonnegative on nonnegative energies. -/
theorem heatOrder (t T x : ℝ) (ht : t ≤ T) (hx : 0 ≤ x) :
    0 ≤ Real.exp (-t*x) - Real.exp (-T*x) := by
  rw [sub_nonneg, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (neg_le_neg ht) hx

theorem nearVacuumLoss (t T a x : ℝ) (ht : 0 ≤ t) (hT : 0 ≤ T)
    (hx : 0 ≤ x) (ha : x ≤ a) : Real.exp (-t*x) - Real.exp (-T*x) ≤ T*a := by
  have h := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hx)
  linarith [Real.add_one_le_exp (-T*x), mul_le_mul_of_nonneg_left ha hT]

theorem highHeatLoss (t T g x : ℝ) (ht : 0 ≤ t) (hg : g ≤ x) :
    Real.exp (-t*x) - Real.exp (-T*x) ≤ Real.exp (-t*g) := by
  have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hg (neg_nonpos.mpr ht))
  linarith [Real.exp_pos (-T*x)]

/-- Minimal character fraction in any subgroup of the signed cubic group. -/
theorem characterFraction (d w : ℝ) (hd : 1 ≤ d) (hw : 0 < w) (hw' : w ≤ 48) :
    1/48 ≤ d^2 / w := by
  rw [le_div_iff₀ hw]
  nlinarith [sq_nonneg (d-1)]

/-- Quantitative surplus in Section 5.5 after all four losses. -/
theorem rankSurplus (C r z a b c d e : ℝ) (hC : 0 < C) (hz : 0 ≤ z)
    (ha : z/96 ≤ a) (hb : b ≤ z/1000) (hc : c ≤ z/1000)
    (hd : d ≤ z/1000) (he : e ≤ z/1000)
    (h : a - b - c - d - e ≤ C*r) : z/(160*C) ≤ r := by
  rw [div_le_iff₀ (by positivity : 0 < 160*C)]
  linarith

/-- Each binned pair corresponds to a displacement at most twice the cutoff. -/
theorem sameSidePhase (p q d M ξ : ℝ) (h : |p-q| ≤ ξ) (hd : |d| ≤ 2*M) :
    |(p-q)*d| ≤ 2*M*ξ := by
  rw [abs_mul, mul_comm]
  exact mul_le_mul hd h (abs_nonneg _) ((abs_nonneg _).trans hd)

/-- A moved scalar slot with distinct magnitude cannot cancel, for either sign. -/
theorem changedSlot (x y η : ℝ) (h : η ≤ |(|x| - |y|)|) :
    η ≤ |x-y| ∧ η ≤ |x+y| := by
  constructor
  · exact h.trans (abs_abs_sub_abs_le _ _)
  · simpa only [abs_neg, sub_neg_eq_add] using
      (show η ≤ |x- -y| from (by simpa only [abs_neg] using
        (show η ≤ |(|x| - |y|)| from h) : η ≤ |(|x| - |-y|)|).trans
          (abs_abs_sub_abs_le _ _))

/-- Reversal of an unchanged nonzero slot doubles its mismatch. -/
theorem reversedSlot (x η : ℝ) (h : η ≤ |x|) : 2*η ≤ |x - -x| := by
  rw [sub_neg_eq_add, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- After choosing j, the dyadic tail beats any prescribed power. -/
theorem tailMargin (s A j : ℝ) (h : 6*s + 2*A < j) :
    3*s - j/2 < -A := by
  linarith

/-- Explicit spatial cut and decay power in the last proof of Theorem 1.3. -/
theorem decayChoices (γ g s : ℝ) (hs : 0 < s) (hg : 0 < g) (h : g < γ) :
    ∃ c δ A : ℝ, 0 < c ∧ 0 < δ ∧ 0 < A ∧ 3*s*c + s*δ < γ-g ∧ g < A*c := by
  let c := (γ-g)/(8*s)
  have hc : 0 < c := div_pos (sub_pos.mpr h) (by positivity)
  refine ⟨c,c,(2*g)/c,hc,hc,by positivity,?_,?_⟩
  · have hsc : s*c = (γ-g)/8 := by
      unfold c
      field_simp
      ring
    linarith
  · rw [div_mul_cancel₀ _ hc.ne']
    linarith

open Filter Topology

/-- The two exponential errors vanish after optimizing *outside* the regulator limit. -/
theorem upperDecay (x γ g s c δ A B D : ℝ) (hx : 0 ≤ x)
    (he : 3*s*c + s*δ < γ-g) (hf : g < A*c)
    (h : ∀ t : ℝ, 0 ≤ t → x ≤ B * Real.exp (-((γ-g-3*s*c-s*δ)*t)) +
      D * Real.exp (-((A*c-g)*t))) : x = 0 := by
  have decay (a : ℝ) (ha : 0 < a) :
      Tendsto (fun t : ℝ => Real.exp (-(a*t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos ha).mpr tendsto_id)
  have hh := ((decay (γ-g-3*s*c-s*δ) (by linarith)).const_mul B).add
    ((decay (A*c-g) (sub_pos.mpr hf)).const_mul D)
  rw [mul_zero, mul_zero, add_zero] at hh
  exact le_antisymm (ge_of_tendsto hh ((eventually_ge_atTop 0).mono h)) hx

end StationaryBand

#print axioms StationaryBand.massFromCount
#print axioms StationaryBand.bandSlack
#print axioms StationaryBand.transverseRadius
#print axioms StationaryBand.dispersion
#print axioms StationaryBand.exchangeableSlots
#print axioms StationaryBand.sampleWithoutReplacement
#print axioms StationaryBand.cubeMass
#print axioms StationaryBand.heatOrder
#print axioms StationaryBand.nearVacuumLoss
#print axioms StationaryBand.highHeatLoss
#print axioms StationaryBand.characterFraction
#print axioms StationaryBand.rankSurplus
#print axioms StationaryBand.sameSidePhase
#print axioms StationaryBand.changedSlot
#print axioms StationaryBand.reversedSlot
#print axioms StationaryBand.tailMargin
#print axioms StationaryBand.decayChoices
#print axioms StationaryBand.upperDecay

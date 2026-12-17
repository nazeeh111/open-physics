import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite inequalities in "Positive energy differences at fixed momentum
and phase-resolved vacuum thresholds". The analytic trace estimates,
the exchangeable representation and the continuum comparison are separate.
-/

noncomputable section
namespace TransitionThreshold

/-- One side of the geometric sum comparison for clipping thermal differences. -/
theorem geometric_upper {z : ℝ} (hz : 0 ≤ z) (h₁ : z ≤ 1) (n : ℕ) :
    1 - z^n ≤ (n : ℝ) * (1-z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right (pow_le_one₀ hz h₁ (n := n)) (sub_nonneg.mpr h₁)
    rw [pow_succ, Nat.cast_succ]
    nlinarith

/-- A lower bound on the same series in terms of its last term. -/
theorem geometric_lower {z : ℝ} (hz : 0 ≤ z) (h₁ : z ≤ 1) (m : ℕ) :
    (m : ℝ) * z^m * (1-z) ≤ 1 - z^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have p : z^(m+1) ≤ z^m := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hz m) h₁
    have q := mul_le_mul_of_nonneg_right p (sub_nonneg.mpr h₁)
    have r := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ (m : ℝ))
    rw [Nat.cast_succ]
    rw [pow_succ] at q r ⊢
    linarith

/-- Uniform reverse-trace loss for a time shift n and remaining length m. -/
theorem clipping {z : ℝ} (hz : 0 ≤ z) (h₁ : z ≤ 1) (m n : ℕ) (hm : 0 < m) :
    z^m * (1 - z^n) ≤ (n : ℝ) / m := by
  have mp : 0 < (m : ℝ) := by positivity
  have h := mul_le_mul_of_nonneg_left (geometric_upper hz h₁ n) (pow_nonneg hz m)
  apply (le_div_iff₀ mp).mpr
  calc
    _ ≤ z^m * ((n : ℝ) * (1-z)) * m := mul_le_mul_of_nonneg_right h mp.le
    _ = (n : ℝ) * (m * z^m * (1-z)) := by ring
    _ ≤ (n : ℝ) * 1 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (geometric_lower hz h₁ m).trans (sub_le_self _ (pow_nonneg hz m))
    _ = _ := by ring

/-- For a pair with prescribed sum only its internal displacement matters. -/
theorem bin_phase {x y p p' q q' ξ M : ℝ} (hs : p + q = p' + q')
    (hf : |p-p'| ≤ ξ) (hd : |x-y| ≤ 2*M) :
    |(p*x+q*y) - (p'*x+q'*y)| ≤ 2*M*ξ := by
  have h : q-q' = -(p-p') := by linarith
  have k : (p*x+q*y) - (p'*x+q'*y) = (x-y)*(p-p') := by
    rw [show q = q' - (p-p') by linarith]
    ring
  rw [k, abs_mul]
  exact mul_le_mul hd hf (abs_nonneg _) ((abs_nonneg _).trans hd)

/-- Difference frequencies have slope two in the free coordinate. -/
theorem paired_slope {p p' q q' : ℝ} (hs : p + q = p' + q') :
    (p-q) - (p'-q') = 2*(p-p') := by linarith

variable {ι : Type*}

/-- Positive common detections persist under an arbitrary finite mixing law. -/
theorem barycenter_lower (s : Finset ι) (w p : ι → ℝ) (n : ℕ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (hp : ∀ i ∈ s, 0 ≤ p i) :
    (∑ i ∈ s, w i * p i)^n ≤ ∑ i ∈ s, w i * p i^n := by
  have h : ∀ i ∈ s, p i ∈ Set.Ici (0 : ℝ) := hp
  simpa only [smul_eq_mul] using (convexOn_pow (𝕜 := ℝ) n).map_sum_le hw hs h

/-- Finite product perturbation after scaling factors to the unit ball. -/
theorem product_error (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i-g i| := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hs : |∏ j ∈ s, f j| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun j _ => hf j)
    refine (abs_sub_le _ (g i * ∏ j ∈ s, f j) _).trans (add_le_add ?_ ?_)
    · rw [← sub_mul, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hs
    · rw [← mul_sub, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hg i)).trans ih

/-- The cone argument uses the norm on the mass and momentum vector. -/
theorem summed_support {V : Type*} [SeminormedAddCommGroup V]
    (s : Finset ι) (p : ι → V) (E : ι → ℝ)
    (support : ∀ i ∈ s, ‖p i‖ ≤ E i) :
    ‖∑ i ∈ s, p i‖ ≤ ∑ i ∈ s, E i :=
  (norm_sum_le s p).trans (Finset.sum_le_sum support)

/-- The scalar part of trace trimming. The arrays can be padded with
zeros after the end of the two ordered spectra. -/
theorem trimmed_interlacing (n d : ℕ) (a b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hlo : ∀ i, a (d+i) ≤ b i) (hhi : ∀ i, b i ≤ a i) :
    (∑ i ∈ Finset.range n, a (d+i)) ≤ ∑ i ∈ Finset.range n, b i ∧
    (∑ i ∈ Finset.range n, b i) ≤
       (∑ i ∈ Finset.range n, a (d+i)) + ∑ i ∈ Finset.range d, b i := by
  constructor
  · exact Finset.sum_le_sum (fun i _ => hlo i)
  calc
    _ ≤ ∑ i ∈ Finset.range (d+n), b i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.range_mono (Nat.le_add_left n d)
      · exact fun i _ _ => hb i
    _ ≤ _ := by
      rw [Finset.sum_range_add, add_comm]
      exact add_le_add_right (Finset.sum_le_sum (fun i _ => hhi (d + i))) _

/-- The part of a nonnegative spectrum below the inspection threshold
costs no more than the threshold times the list size. -/
theorem low_part (s : Finset ι) (a : ι → ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    (∑ i ∈ s, a i) ≤
        (∑ i ∈ s, if ε < a i then a i else 0) + (s.card : ℝ) * ε := by
  have h : ∀ i, a i ≤ (if ε < a i then a i else 0) + ε := by
    intro i
    split <;> linarith
  have hs := Finset.sum_le_sum (s := s) (fun i _ => h i)
  rwa [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs

/-- Quantitative cancellation of a possibly tiny common phase weight. -/
theorem selector_ratio {a b A B c ε : ℝ}
    (hc : 0 < c) (hA : 0 ≤ A) (hAB : A ≤ B) (hε : 0 ≤ ε) (hB : ε < B)
    (ha : |a-c*A| ≤ c*ε) (hb : |b-c*B| ≤ c*ε) :
    0 < b ∧ |a/b-A/B| ≤ 2*ε/(B-ε) := by
  have posB : 0 < B := hε.trans_lt hB
  have hd : 0 < B-ε := sub_pos.mpr hB
  have low : c*(B-ε) ≤ b := by linarith [(abs_le.mp hb).1]
  have posb := (mul_pos hc hd).trans_le low
  have h₁ : |a*B-b*A| ≤ 2*c*ε*B := by
    rw [show a*B-b*A = (a-c*A)*B + (-(b-c*B))*A by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos posB, abs_of_nonneg hA]
    have p := mul_le_mul_of_nonneg_right ha posB.le
    have q := mul_le_mul hb hAB hA (mul_nonneg hc.le hε)
    linarith
  refine ⟨posb, ?_⟩
  rw [show a/b-A/B = (a*B-b*A)/(b*B) by field_simp,
    abs_div, abs_of_pos (mul_pos posb posB)]
  apply (div_le_div_iff₀ (mul_pos posb posB) hd).mpr
  calc
    _ ≤ 2*c*ε*B*(B-ε) := mul_le_mul_of_nonneg_right h₁ hd.le
    _ = (2*ε*B)*(c*(B-ε)) := by ring
    _ ≤ (2*ε*B)*b := mul_le_mul_of_nonneg_left low (by positivity)
    _ = _ := by ring

#print axioms trimmed_interlacing
#print axioms low_part
#print axioms selector_ratio

#print axioms geometric_upper
#print axioms geometric_lower
#print axioms clipping
#print axioms bin_phase
#print axioms paired_slope
#print axioms barycenter_lower
#print axioms product_error
#print axioms summed_support

end TransitionThreshold

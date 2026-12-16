import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-!
The three consecutive periods in signed entropy transport.

Each cell uses the relative time coordinate u = x - r in [0,1].
After cancellation of x against the logarithmic time measure, the
density is the interpolated level weight times the curvature J divided
by the scale. We prove the cell integral, its finite telescoping sum,
and the signed response in the coupling for each fixed position in a
cell. The Wilson partition derivative is an explicit hypothesis.
-/

noncomputable section
namespace LevelResponse
open Finset

/-- Numerical Rényi entropy from two consecutive log partition functions. -/
def Q (F : ℕ → ℝ) (r : ℕ) : ℝ :=
  (r + 1 : ℝ) * F r - r * F (r + 1)

/-- Negative of the coupling derivative, written in terms of magnetic means. -/
def D (M : ℕ → ℝ) (r : ℕ) : ℝ :=
  (r : ℝ) * (r + 1 : ℝ) * (M r - M (r + 1))

/-- Positive curvature for a strictly log-convex trace. -/
def J (F : ℕ → ℝ) (r : ℕ) : ℝ :=
  (r + 1 : ℝ) * (F r - 2 * F (r + 1) + F (r + 1 + 1))

def segment (v : ℕ → ℝ) (r : ℕ) (u : ℝ) : ℝ :=
  (1 - u) * v r + u * v (r + 1)

theorem consecutive (F : ℕ → ℝ) (r : ℕ) :
    Q F r - Q F (r + 1) = J F r := by
  simp only [Q, J, Nat.cast_add, Nat.cast_one]
  ring

theorem segment_deriv (F : ℕ → ℝ) (r : ℕ) (u : ℝ) :
    HasDerivAt (segment (Q F) r) (-(J F r)) u := by
  rw [← consecutive]
  unfold segment
  convert (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).mul_const (Q F r)).add
    ((hasDerivAt_id' u).mul_const (Q F (r + 1))) using 1
  ring

/-- Integrate a level weight with the sign from a negative derivative. -/
theorem signed_primitive (Φ φ v w : ℝ → ℝ) (a b scale : ℝ)
    (hΦ : ∀ y, HasDerivAt Φ (φ y) y) (hφ : Continuous φ)
    (hv : ∀ x, HasDerivAt v (-(w x)) x) (hw : Continuous w) :
    (∫ x in a..b, φ (v x / scale) * w x / scale) =
      Φ (v a / scale) - Φ (v b / scale) := by
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have hc : Continuous (fun x => φ (v x / scale) * w x / scale) :=
    ((hφ.comp (cv.div_const scale)).mul hw).div_const scale
  have hd (x : ℝ) :
      HasDerivAt (fun y => -(Φ (v y / scale))) (φ (v x / scale) * w x / scale) x := by
    convert ((hΦ (v x / scale)).comp x ((hv x).div_const scale)).neg using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hc.intervalIntegrable a b)]
  ring

/-- The curvature mass in a cell does not require division by J. -/
theorem unit_interval (F : ℕ → ℝ) (Φ φ : ℝ → ℝ) (scale : ℝ)
    (hΦ : ∀ y, HasDerivAt Φ (φ y) y) (hφ : Continuous φ) (r : ℕ) :
    (∫ u in (0 : ℝ)..1, φ (segment (Q F) r u / scale) * J F r / scale) =
      Φ (Q F r / scale) - Φ (Q F (r + 1) / scale) := by
  simpa only [segment, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] using
    signed_primitive Φ φ (segment (Q F) r) (fun _ => J F r) 0 1 scale
      hΦ hφ (segment_deriv F r) continuous_const

theorem sum_intervals (F : ℕ → ℝ) (Φ φ : ℝ → ℝ) (scale : ℝ)
    (hΦ : ∀ y, HasDerivAt Φ (φ y) y) (hφ : Continuous φ) (start count : ℕ) :
    (∑ i ∈ range count, ∫ u in (0 : ℝ)..1,
      φ (segment (Q F) (start + i) u / scale) * J F (start + i) / scale) =
      Φ (Q F start / scale) - Φ (Q F (start + count) / scale) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [sum_range_succ, ih, unit_interval F Φ φ scale hΦ hφ, Nat.add_succ,
      Nat.succ_eq_add_one]
    ring

theorem normalized_sum (F : ℕ → ℝ) (Φ φ : ℝ → ℝ) (scale : ℝ)
    (hΦ : ∀ y, HasDerivAt Φ (φ y) y) (hφ : Continuous φ) (count : ℕ)
    (hstart : Φ (Q F 1 / scale) = 1) (hend : Φ (Q F (1 + count) / scale) = 0) :
    (∑ i ∈ range count, ∫ u in (0 : ℝ)..1,
      φ (segment (Q F) (1 + i) u / scale) * J F (1 + i) / scale) = 1 := by
  rw [sum_intervals F Φ φ scale hΦ hφ, hstart, hend, sub_zero]

theorem coupling_deriv (F M : ℝ → ℕ → ℝ) (b : ℝ) (r : ℕ)
    (hF : ∀ j ≥ r, HasDerivAt (fun x => F x j) (-(j : ℝ) * M b j) b) :
    HasDerivAt (fun x => Q (F x) r) (-(D (M b) r)) b := by
  unfold Q D
  convert ((hF r le_rfl).const_mul (r + 1 : ℝ)).sub
    ((hF (r + 1) (Nat.le_succ r)).const_mul (r : ℝ)) using 1
  simp only [Nat.cast_add, Nat.cast_one]
  ring

/-- Signed inner response at a fixed relative period u, including cell endpoints. -/
theorem coupling_integral (F M : ℝ → ℕ → ℝ) (Φ φ : ℝ → ℝ) (r : ℕ)
    (u scale a b : ℝ) (hΦ : ∀ y, HasDerivAt Φ (φ y) y) (hφ : Continuous φ)
    (hF : ∀ x, ∀ j ≥ r, HasDerivAt (fun y => F y j) (-(j : ℝ) * M x j) x)
    (hM : ∀ j, Continuous (fun x => M x j)) :
    (∫ x in a..b, φ (segment (Q (F x)) r u / scale) *
      segment (D (M x)) r u / scale) =
      Φ (segment (Q (F a)) r u / scale) - Φ (segment (Q (F b)) r u / scale) := by
  apply signed_primitive Φ φ (fun x => segment (Q (F x)) r u)
    (fun x => segment (D (M x)) r u) a b scale hΦ hφ
  · intro x
    have h := coupling_deriv F M x r (hF x)
    have h' := coupling_deriv F M x (r + 1) fun j hj =>
      hF x j ((Nat.le_succ r).trans hj)
    unfold segment
    convert (h.const_mul (1 - u)).add (h'.const_mul u) using 1
    ring
  · have hc (j : ℕ) : Continuous (fun x => D (M x) j) :=
      continuous_const.mul ((hM j).sub (hM (j + 1)))
    exact (continuous_const.mul (hc r)).add (continuous_const.mul (hc (r + 1)))


open MeasureTheory Set

/-- A compact rectangle suffices for changing the order of integration. -/
private theorem rectangle_swap (f : ℝ → ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc (0 : ℝ) 1)) :
    (∫ x in a..b, ∫ u in (0 : ℝ)..1, f x u) =
      ∫ u in (0 : ℝ)..1, ∫ x in a..b, f x u := by
  have hi : IntegrableOn (Function.uncurry f)
      (Icc a b ×ˢ Icc (0 : ℝ) 1) (volume.prod volume) :=
    ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) hf
  have hj : IntegrableOn (Function.uncurry f)
      (Ioc a b ×ˢ Ioc (0 : ℝ) 1) (volume.prod volume) :=
    hi.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [IntegrableOn, ← Measure.prod_restrict] at hj
  simp only [intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  exact integral_integral_swap hj

/-- Signed response on one whole time cell with logarithmic time measure.
The order on the left is coupling outside and period inside. -/
theorem signed_cell (F M : ℝ → ℕ → ℝ) (Φ φ : ℝ → ℝ) (r : ℕ) (hr : 0 < r)
    (scale a b : ℝ) (hab : a ≤ b)
    (hΦ : ∀ y, HasDerivAt Φ (φ y) y) (hφ : Continuous φ)
    (hF : ∀ x, ∀ j ≥ r, HasDerivAt (fun y => F y j) (-(j : ℝ) * M x j) x)
    (hM : ∀ j, Continuous (fun x => M x j)) :
    (∫ x in a..b, ∫ u in (0 : ℝ)..1,
      -(φ (segment (Q (F x)) r u / scale) *
        segment (D (M x)) r u / scale) / ((r : ℝ) + u)) =
    ∫ u in (0 : ℝ)..1,
      (Φ (segment (Q (F b)) r u / scale) -
       Φ (segment (Q (F a)) r u / scale)) / ((r : ℝ) + u) := by
  let g : ℝ → ℝ → ℝ := fun x u =>
    -(φ (segment (Q (F x)) r u / scale) *
      segment (D (M x)) r u / scale) / ((r : ℝ) + u)
  have cq (j : ℕ) (hj : r ≤ j) : Continuous (fun x => Q (F x) j) :=
    continuous_iff_continuousAt.mpr fun x =>
      (coupling_deriv F M x j fun i hi => hF x i (hj.trans hi)).continuousAt
  have cd (j : ℕ) : Continuous (fun x => D (M x) j) :=
    continuous_const.mul ((hM j).sub (hM (j + 1)))
  have hq : Continuous (fun z : ℝ × ℝ => segment (Q (F z.1)) r z.2) :=
    ((continuous_const.sub continuous_snd).mul ((cq r le_rfl).comp continuous_fst)).add
      (continuous_snd.mul ((cq (r + 1) (Nat.le_succ r)).comp continuous_fst))
  have hd : Continuous (fun z : ℝ × ℝ => segment (D (M z.1)) r z.2) :=
    ((continuous_const.sub continuous_snd).mul ((cd r).comp continuous_fst)).add
      (continuous_snd.mul ((cd (r + 1)).comp continuous_fst))
  have hg : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Icc (0 : ℝ) 1) := by
    have hn := (((hφ.comp (hq.div_const scale)).mul hd).div_const scale).neg
    exact hn.continuousOn.div
      (continuous_const.add continuous_snd).continuousOn fun z hz =>
        (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hr) hz.2.1).ne'
  refine (rectangle_swap g a b hab hg).trans ?_
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only [g]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_neg,
    coupling_integral F M Φ φ r u scale a b hΦ hφ hF hM, neg_sub]

#print axioms LevelResponse.signed_cell

#print axioms LevelResponse.normalized_sum
#print axioms LevelResponse.coupling_integral
end LevelResponse



#print axioms LevelResponse.consecutive
#print axioms LevelResponse.coupling_deriv
#print axioms LevelResponse.segment_deriv
#print axioms LevelResponse.signed_primitive
#print axioms LevelResponse.sum_intervals
#print axioms LevelResponse.unit_interval

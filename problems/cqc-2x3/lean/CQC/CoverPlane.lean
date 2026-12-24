import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Upward closure of the supporting-plane test on the open quadrant.
We use a single crossing at p² = 1/(x²+xz+z²). The proof below compares
genuine integrals. It does not need to approximate an integral by a sum. -/
noncomputable section
namespace CQC.Cover.Plane
open Set MeasureTheory

def denom (a b t : ℝ) : ℝ :=
  (1-(a+b)*t)*(1-a*t)*(1-b*t)

def kernel (a b c t : ℝ) : ℝ :=
  t*(c*t-1) / denom a b t

def signIntegral (a b c : ℝ) : ℝ :=
  ∫ p in (0:ℝ)..1, kernel a b c (p^2)

theorem denom_pos {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : a+b < 1) (ht : t ∈ Icc (0:ℝ) 1) : 0 < denom a b t := by
  have pos : ∀ r : ℝ, 0 ≤ r → r < 1 → 0 < 1-r*t := by
    intro r h h'
    nlinarith [ht.2]
  exact mul_pos (mul_pos (pos _ (add_nonneg ha hb) hc) (pos _ ha (by linarith)))
    (pos _ hb (by linarith))

theorem fraction_step {a A u v : ℝ} (h : a ≤ A) (h1 : u ≤ v) :
    (1-a*u)*(1-A*v) ≤ (1-a*v)*(1-A*u) := by
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h1)]

theorem increasing {a A b B u v : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : a ≤ A) (hB : b ≤ B)
    (hd : A+B < 1) (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (h : u ≤ v) :
    denom a b u * denom A B v ≤ denom a b v * denom A B u := by
  have h0 := ha.trans hA
  have h1 := hb.trans hB
  have aux : ∀ x X : ℝ, 0 ≤ x → x ≤ X → X < 1 →
      0 ≤ (1-x*u)*(1-X*v) ∧
      (1-x*u)*(1-X*v) ≤ (1-x*v)*(1-X*u) := by
    intro x X hx hxX hX
    have hY := hx.trans hxX
    refine ⟨mul_nonneg ?_ ?_, fraction_step hxX h⟩
    · nlinarith [hu.2]
    · nlinarith [hv.2]
  obtain ⟨p, hp⟩ := aux (a+b) (A+B) (add_nonneg ha hb) (add_le_add hA hB) hd
  obtain ⟨q, hq⟩ := aux a A ha hA (by linarith)
  obtain ⟨r, hr⟩ := aux b B hb hB (by linarith)
  have pq := mul_le_mul hp hq q (p.trans hp)
  have pqr := mul_le_mul pq hr r ((mul_nonneg p q).trans pq)
  unfold denom
  linarith only [pqr]

theorem crossing {a A b B c C t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : a ≤ A) (hB : b ≤ B)
    (hd : A+B < 1) (hc : 1 < c) (hC : c ≤ C) (ht : t ∈ Icc (0:ℝ) 1) :
    (denom a b (1/c) / denom A B (1/c)) * kernel a b c t ≤ kernel A B C t := by
  have pc : 0 < c := by linarith
  have hu : 1/c ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_iff₀ pc).mpr (by linarith)⟩
  have pa := ha.trans hA
  have pb := hb.trans hB
  have du := denom_pos pa pb hd hu
  have dt := denom_pos ha hb (show a+b < 1 by linarith) ht
  have Dt := denom_pos pa pb hd ht
  have h0 := ht.1
  unfold kernel
  apply le_trans _ (div_le_div_of_nonneg_right
     (mul_le_mul_of_nonneg_left (sub_le_sub_right (mul_le_mul_of_nonneg_right hC h0) 1) h0)
     Dt.le)
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos du dt) Dt]
  have ineq : (denom a b (1/c) * denom A B t) * (t*(c*t-1)) ≤
      (denom a b t * denom A B (1/c)) * (t*(c*t-1)) := by
    rcases le_total (1/c) t with h|h
    · have tv := (div_le_iff₀ pc).mp h
      exact mul_le_mul_of_nonneg_right (increasing ha hb hA hB hd hu ht h)
        (mul_nonneg h0 (by linarith))
    · have tv := (le_div_iff₀ pc).mp h
      exact mul_le_mul_of_nonpos_right (increasing ha hb hA hB hd ht hu h)
        (mul_nonpos_of_nonneg_of_nonpos h0 (by linarith))
  linarith only [ineq]

theorem square_mem {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) : p^2 ∈ Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _, by nlinarith [hp.1, hp.2]⟩

theorem integrable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : a+b<1) (c : ℝ) :
    IntervalIntegrable (fun p => kernel a b c (p^2)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  unfold kernel
  refine ContinuousOn.div (by fun_prop) ?_ (fun p hp => (denom_pos ha hb hd (square_mem hp)).ne')
  unfold denom
  fun_prop

theorem strict_extension {a A b B c C : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : a ≤ A) (hB : b ≤ B)
    (hd : A+B < 1) (hC : c ≤ C) (hs : 0 < signIntegral a b c) :
    0 < signIntegral A B C := by
  have hsmall : a+b < 1 := by linarith
  have ia := integrable ha hb hsmall c
  have ib := integrable (ha.trans hA) (hb.trans hB) hd C
  have hc : 1 < c := by
    by_contra! hh
    have hh0 : IntervalIntegrable (fun _ : ℝ => (0:ℝ)) volume 0 1 :=
      intervalIntegrable_const
    have z := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) ia hh0
      (by
        intro p hp
        have h := square_mem hp
        unfold kernel
        apply div_nonpos_of_nonpos_of_nonneg _ (denom_pos ha hb hsmall h).le
        apply mul_nonpos_of_nonneg_of_nonpos h.1
        nlinarith [h.2, mul_le_mul_of_nonneg_right hh h.1])
    simp only [intervalIntegral.integral_zero] at z
    exact (not_le.mpr hs) z
  have pc : 0 < c := by linarith
  have hu : 1/c ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_iff₀ pc).mpr (by linarith)⟩
  let k := denom a b (1/c) / denom A B (1/c)
  have hk : 0 < k := div_pos (denom_pos ha hb hsmall hu)
    (denom_pos (ha.trans hA) (hb.trans hB) hd hu)
  have ik : IntervalIntegrable (fun p => k * kernel a b c (p^2)) volume 0 1 :=
    ia.const_mul k
  have h := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) ik ib
    (fun _ hp => crossing ha hb hA hB hd hc hC (square_mem hp))
  rw [intervalIntegral.integral_const_mul] at h
  exact (mul_pos hk hs).trans_le h

theorem supporting_region {x z X Z : ℝ}
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hX : x ≤ X) (hZ : z ≤ Z)
    (hd : X^2+Z^2 < 1)
    (hs : 0 < signIntegral (x^2) (z^2) (x^2+z^2+x*z)) :
    0 < signIntegral (X^2) (Z^2) (X^2+Z^2+X*Z) := by
  have e : x^2 ≤ X^2 := by nlinarith
  have f : z^2 ≤ Z^2 := by nlinarith
  exact strict_extension (sq_nonneg x) (sq_nonneg z) e f hd
    (add_le_add (add_le_add e f) (mul_le_mul hX hZ hz (hx.trans hX))) hs

theorem kernel_identity (x z t : ℝ) (h₁ : 1-(x^2+z^2)*t ≠ 0)
    (h₂ : 1-x^2*t ≠ 0) (h₃ : 1-z^2*t ≠ 0) :
    1/(1-(x^2+z^2)*t) - (1+x*z*t)/((1-x^2*t)*(1-z^2*t)) =
      x*z*kernel (x^2) (z^2) (x^2+z^2+x*z) t := by
  unfold kernel denom
  field_simp
  ring

end CQC.Cover.Plane

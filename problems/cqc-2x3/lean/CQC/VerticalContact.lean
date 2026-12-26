import CQC.VerticalSecond
import CQC.VerticalTruncate

/-! The exact second differences and their downward truncations
for s K(s,t) in the first direction and t K(s,t) in the second. -/
noncomputable section
namespace CQC.Cover.Vertical
open Finset

def horizontal (s t w : ℝ) (n : ℕ) :=
  (baseSecond s t w n / ((n:ℝ)+2)) / (2*(n:ℝ)+3)

def verticalSecond (s t v : ℝ) (n : ℕ) :=
  (baseSecond t s v n / ((n:ℝ)+2)-c*powerSecond t v n) / (2*(n:ℝ)+3)

theorem horizontal_identity (s t w : ℝ) (n : ℕ) :
    w*kTerm w t n - s*kTerm s t n - (w-s)*termD s t n =
      (w-s)^2 * horizontal s t w n := by
  rw [k_base,k_base,d_base,horizontal]
  have h := base_second s t w n
  have ha : 0 < (n:ℝ)+2 := by positivity
  have h₁ := congrArg (fun x : ℝ => x*((n:ℝ)+2)⁻¹*(2*(n:ℝ)+3)⁻¹) h
  have h₂ := congrArg (fun x : ℝ => (w-s)*x*base s t n*(2*(n:ℝ)+3)⁻¹)
    (mul_inv_cancel₀ ha.ne')
  simp only [div_eq_mul_inv]
  linarith only [h₁,h₂]

theorem vertical_identity (s t v : ℝ) (n : ℕ) :
    v*kTerm s v n - t*kTerm s t n - (v-t)*wTerm s t n =
      (v-t)^2 * verticalSecond s t v n := by
  rw [k_base,k_base,w_base,verticalSecond,both_swap v s,both_swap t s]
  have h := base_second t s v n
  have e := power_second t v n
  rw [pow_succ,pow_succ] at e
  have ha : 0 < (n:ℝ)+2 := by positivity
  have h₁ := congrArg (fun x : ℝ => x*((n:ℝ)+2)⁻¹*(2*(n:ℝ)+3)⁻¹) h
  have h₂ := congrArg (fun x : ℝ => (v-t)*x*base t s n*(2*(n:ℝ)+3)⁻¹)
    (mul_inv_cancel₀ ha.ne')
  have h₃ := congrArg (fun x : ℝ => c*x*(2*(n:ℝ)+3)⁻¹) e
  simp only [div_eq_mul_inv]
  linarith only [h₁,h₂,h₃]

theorem lower_sum {f g h : ℕ → ℝ} {a b A B C : ℝ}
    (hf : HasSum f A) (hg : HasSum g B) (hh : HasSum h C)
    (p : ℕ → ℝ) (he : ∀ i, b*g i-a*f i-(b-a)*h i = (b-a)^2*p i)
    (hp : ∀ i, 0 ≤ b*g i-a*f i-(b-a)*h i) (n : ℕ) :
    (b-a)^2 * partialSum p n ≤ b*B-a*A-(b-a)*C := by
  have hu := ((hg.mul_left b).sub (hf.mul_left a)).sub (hh.mul_left (b-a))
  have ht := hu.summable.sum_le_tsum (range n) (fun i _ => hp i)
  rw [hu.tsum_eq] at ht
  rw [partialSum,mul_sum]
  simpa only [he] using ht

variable {s t w v : ℝ}

theorem horizontal_lower (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : 0 ≤ w)
    (hd : s+t < 1) (he : w+t < 1) (n : ℕ) :
    (w-s)^2 * partialSum (horizontal s t w) n ≤
      w*K w t-s*K s t-(w-s)*D s t := by
  refine lower_sum (outer_series hs ht hd).1 (outer_series hw ht he).1 (series_D hs ht hd)
    _ (horizontal_identity s t w) ?_ n
  intro i
  rw [horizontal_identity,horizontal]
  exact mul_nonneg (sq_nonneg _)
    (div_nonneg (div_nonneg (baseSecond_nonneg hs ht hw i) (by positivity)) (by positivity))

theorem vertical_lower (hs : 0 ≤ s) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (hd : s+t < 1) (he : s+v < 1) (n : ℕ) :
    (v-t)^2 * partialSum (verticalSecond s t v) n ≤
      v*K s v-t*K s t-(v-t)*W s t := by
  refine lower_sum (outer_series hs ht hd).1 (outer_series hs hv he).1
    (outer_series hs ht hd).2 _ (vertical_identity s t v) ?_ n
  intro i
  linarith only [integrated_support hs ht hv i]

end CQC.Cover.Vertical

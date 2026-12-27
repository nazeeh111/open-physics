import CQC.FifthRest

/-! An exact two by two test for the four absolute values in
the higher-term cost. It is preserved under any nonzero combination
with nonnegative real weights. -/
namespace CQC.Cover.Boxes.Recorded.Limit
open Finset

def size {K : Type} [Ring K] [LinearOrder K] (a b c d : K) := |a|+|b|+|c|+|d|

def certify (a b c d l k : ℤ) :=
  decide (0 < l ∧ (size a b c d)^2 ≤ l*k)

noncomputable section

theorem cast {a b c d l k : ℤ} (h : certify a b c d l k = true) :
    (0:ℝ) < l ∧ size (a:ℝ) b c d ^ 2 ≤ (l:ℝ)*k := by
  rw [certify,decide_eq_true_eq] at h
  unfold size at h ⊢
  exact_mod_cast h

theorem nonnegative (a b c d : ℝ) : 0 ≤ size a b c d := by
  unfold size; positivity

theorem dual {s l k : ℝ} (h : s^2 ≤ l*k) (hl : 0 < l) (t : ℝ) :
    (2*t)*s ≤ t^2*l+k := by
  apply le_of_mul_le_mul_left _ hl
  linarith only [sq_nonneg (l*t-s),h]

theorem primal {s l k : ℝ} (hs : 0 ≤ s) (hl : 0 < l)
    (h : ∀ t : ℝ, 0 ≤ t → (2*t)*s ≤ t^2*l+k) : s^2 ≤ l*k := by
  have hc := h (s/l) (div_nonneg hs hl.le)
  have he := mul_le_mul_of_nonneg_right hc hl.le
  have he₁ : 2*(s/l)*s*l = 2*s*s := by
    rw [mul_right_comm (2*(s/l)) s l,mul_assoc 2,div_mul_cancel₀ _ hl.ne']
  have he₂ : ((s/l)^2*l+k)*l = s^2+k*l := by
    rw [add_mul,mul_assoc,← sq,← mul_pow,div_mul_cancel₀ _ hl.ne']
  rw [he₁,he₂] at he
  linarith only [he]

variable {ι : Type} [Fintype ι]

def total (w a : ι → ℝ) := ∑ i, w i*a i

theorem absolute {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (a : ι → ℝ) :
    |total w a| ≤ total w (fun i => |a i|) := by
  refine (abs_sum_le_sum_abs _ univ).trans_eq ?_
  refine sum_congr rfl fun i _ => ?_
  rw [abs_mul,abs_of_nonneg (hw i)]

theorem sum_bound {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (a b c d : ι → ℝ) :
    size (total w a) (total w b) (total w c) (total w d) ≤
      total w (fun i => size (a i) (b i) (c i) (d i)) := by
  have h := add_le_add (add_le_add (add_le_add (absolute hw a) (absolute hw b))
    (absolute hw c)) (absolute hw d)
  simpa only [total,size,mul_add,sum_add_distrib] using h

theorem combine {w : ι → ℝ} {a b c d l k : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hp : ∃ i, 0 < w i)
    (h : ∀ i, 0 < l i ∧ size (a i) (b i) (c i) (d i) ^ 2 ≤ l i*k i) :
    size (total w a) (total w b) (total w c) (total w d) ^ 2 ≤ total w l * total w k := by
  have hl : 0 < total w l := by
    obtain ⟨i,hi⟩ := hp
    exact sum_pos' (fun j _ => mul_nonneg (hw j) (h j).1.le)
      ⟨i,mem_univ i,mul_pos hi (h i).1⟩
  refine primal (nonnegative _ _ _ _) hl ?_
  intro t ht
  refine le_trans (mul_le_mul_of_nonneg_left (sum_bound hw a b c d) (by positivity : 0 ≤ 2*t)) ?_
  simp only [total,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hb := mul_le_mul_of_nonneg_left (dual (h i).2 (h i).1 t) (hw i)
  linarith only [hb]

def eval (w : ι → ℝ) (f : ι → ℤ) := total w (fun i => (f i:ℝ))

theorem apply {w : ι → ℝ} {a b c d l k : ι → ℤ} (hw : ∀ i, 0 ≤ w i)
    (hp : ∃ i, 0 < w i)
    (h : ∀ i, certify (a i) (b i) (c i) (d i) (l i) (k i) = true) :
    size (eval w a) (eval w b) (eval w c) (eval w d) ^ 2 ≤ eval w l * eval w k :=
  combine hw hp (fun i => cast (h i))

theorem unscale {x z a f g l k r : ℝ} (hx : 0 ≤ x) (hr : 0 < r)
    (h : size (r*g) (r*(a-z*g)) (r*(x*(f-g))) (r*(x*(z*g-a-z*f))) ^ 2 ≤
      (r*l)*(r*k)) :
    Boxes.ceiling x z a f g ^ 2 ≤ k*l := by
  have he : size (r*g) (r*(a-z*g)) (r*(x*(f-g))) (r*(x*(z*g-a-z*f))) =
      r*Boxes.ceiling x z a f g := by
    simp only [size,Boxes.ceiling,abs_mul,abs_of_nonneg hr.le,abs_of_nonneg hx]
    ring
  rw [he,mul_pow] at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  exact h.trans_eq (by ring)

end
end CQC.Cover.Boxes.Recorded.Limit

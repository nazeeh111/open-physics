import Cloning.Bounds
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Finite steps of the signed incidence reduction

The Walsh decoder uses two bits in the game. The mean-square loss
lemma below is stated for arbitrary finite coordinate and sample sets.
The strict improvement comparison is homogeneous, with no division
or floating point operations. -/
namespace Cloning.Incidence
noncomputable section
abbrev Tag := Bool × Bool

def move (x y : Tag) : Tag := (xor x.1 y.1, xor x.2 y.2)

def phase (r p : Tag) : ℝ :=
  (if r.1 && p.1 then -1 else 1) * (if r.2 && p.2 then -1 else 1)

theorem shifts (r v : Tag) : move r (move r v) = v := by
  rcases r with ⟨a,b⟩
  rcases v with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem walsh (r s : Tag) :
    (∑ p : Tag, phase r p * phase s p) = if r = s then 4 else 0 := by
  rcases r with ⟨a,b⟩
  rcases s with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool,phase]

/-- Column cancellation, before dividing by the decoder and frame scales. -/
theorem decode (f : Tag → Tag → ℝ) (r v : Tag) :
    (∑ p : Tag, phase r p * ∑ s : Tag, phase s p * f s (move s (move r v))) =
      4 * f r v := by
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, walsh]
  simp [ite_mul, shifts]

theorem meanSq {I : Type*} [Fintype I] (w z : I → ℝ) (x : ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (hx : ∑ i, w i * z i = x) :
    x^2 ≤ ∑ i, w i * (z i)^2 := by
  have h : 0 ≤ ∑ i, w i * (z i - x)^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have e : ∀ i, w i * (z i - x)^2 =
      w i * (z i)^2 - w i * z i * (2*x) + w i * x^2 := by intro i; ring
  simp_rw [e] at h
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,hx,ht] at h
  linarith

/-- The amplitudes have a known mean after compressing the private
systems and applying the square root of the success effect. -/
theorem oneTable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (w p : I → ℝ) (z : I → J → ℝ) (target : J → ℝ) (c : ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hx : ∀ j, ∑ i, w i * z i j = c^2 * target j)
    (hp : ∀ i, ∑ j, (z i j)^2 ≤ p i) :
    ∃ i, c^4 * ∑ j, (target j)^2 ≤ p i := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  refine ⟨i, ?_⟩
  calc
    _ = ∑ j, (c^2 * target j)^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j, ∑ k, w k * (z k j)^2 :=
      Finset.sum_le_sum fun j _ => meanSq w (fun k => z k j) _ hw ht (hx j)
    _ = ∑ k, w k * ∑ j, (z k j)^2 := by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ ∑ k, w k * p i := Finset.sum_le_sum fun k h =>
      mul_le_mul_of_nonneg_left ((hp k).trans (hi k h)) (hw k)
    _ = _ := by rw [← Finset.sum_mul,ht,one_mul]

theorem witness {s a b : ℝ} (h : Cloning.Root s) (hb : 0 < b) :
    (9*b < a ∧ 0 < a^3-14*b*a^2+47*a*b^2-26*b^3) ↔ (s+4)*b < a := by
  have hs : 5 < s := by linarith only [h.lo]
  have low := mul_pos (sub_pos.mpr hs) hb
  let x := a-9*b
  let y := (s-5)*b
  let d := 38*b^2+13*b*(x+y)+x^2+x*y+y^2
  have eq : a^3-14*b*a^2+47*a*b^2-26*b^3 = (a-(s+4)*b)*d := by
    have hz := h.zero
    unfold poly at hz
    unfold d x y
    linear_combination b^3 * hz
  have good : 9*b < a → 0 < d := by
    intro ha
    have hx : 0 < x := sub_pos.mpr ha
    have hy : 0 < y := low
    unfold d
    positivity
  rw [eq]
  constructor
  · rintro ⟨ha,g⟩
    exact sub_pos.mp (pos_of_mul_pos_left g (good ha).le)
  · intro ha
    have hq : 9*b < a := by linarith only [low,ha]
    exact ⟨hq,mul_pos (sub_pos.mpr ha) (good hq)⟩

end
end Cloning.Incidence

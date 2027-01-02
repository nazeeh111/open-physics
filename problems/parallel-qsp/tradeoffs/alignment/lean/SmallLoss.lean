import MomentRounding
import LogBudget

/-!
# A simultaneous logarithmic estimate for quadratic deficits

Each polynomial is an input of degree at most two. No sign or size
constraint is imposed globally. The selected subset works at once
for every real test where all values are between zero and 3/4.
-/

noncomputable section
open Finset
namespace Alignment
namespace Vanish

variable {I F : Finset ℕ} {w y : ℕ → ℝ} {t d p : ℕ} {M : ℝ}

theorem term_charge (h :
    |(∑ i ∈ F, y i^(t+1)) - ∑ i ∈ I, w i * y i^(t+1)| ≤
      ((t:ℝ)+2)^2*((3/4)^t*M)) :
    ∑ i ∈ I, w i * term (y i) t ≤ (∑ i ∈ F, term (y i) t) + charge t * M := by
  have p := neg_le_abs ((∑ i ∈ F, y i^(t+1)) - ∑ i ∈ I, w i * y i^(t+1))
  have e := div_le_div_of_nonneg_right (p.trans h)
    (show (0:ℝ) ≤ 2*((t:ℝ)+1) by positivity)
  unfold term charge
  simp_rw [div_eq_mul_inv,← mul_assoc,← sum_mul]
  simp only [div_eq_mul_inv] at e
  linarith only [e]

theorem polynomial_error (hM : 0 ≤ M)
    (h : ∀ t < d, |(∑ i ∈ F, y i^(t+1)) - ∑ i ∈ I, w i * y i^(t+1)| ≤
      ((t:ℝ)+2)^2*((3/4)^t*M)) :
    ∑ i ∈ I, w i * trunc (y i) d ≤ (∑ i ∈ F, trunc (y i) d) + 13*M := by
  have b : ∑ t ∈ range d, ∑ i ∈ I, w i * term (y i) t ≤
      ∑ t ∈ range d, ((∑ i ∈ F, term (y i) t) + charge t*M) :=
    sum_le_sum fun t ht => term_charge (h t (mem_range.mp ht))
  rw [sum_add_distrib,← sum_mul,sum_comm,sum_comm (s := range d)] at b
  unfold trunc
  simp_rw [mul_sum]
  exact b.trans (add_le_add_left (mul_le_mul_of_nonneg_right (charge_budget d) hM) _)

theorem smooth_error (hw : Cube I w) (hs : ∑ i ∈ I, w i = (p:ℝ))
    (hd : 1 ≤ d) (tail : (p:ℝ)*(3/4)^d ≤ 1) (sub : F ⊆ I) (hM : 0 ≤ M)
    (hy : ∀ i ∈ I, 0 ≤ y i ∧ y i ≤ 3/4 ∧ y i ≤ M)
    (h : ∀ t < d, |(∑ i ∈ F, y i^(t+1)) - ∑ i ∈ I, w i * y i^(t+1)| ≤
      ((t:ℝ)+2)^2*((3/4)^t*M)) :
    ∑ i ∈ I, w i * loss (y i) ≤ (∑ i ∈ F, loss (y i)) + 14*M := by
  have rem : ∀ i ∈ I, 0 ≤ loss (y i) - trunc (y i) d ∧
      loss (y i) - trunc (y i) d ≤ M*(3/4)^d := by
    intro i hi
    obtain ⟨a,b,c⟩ := hy i hi
    exact log_remainder a b c hd
  have left : ∑ i ∈ I, w i * (loss (y i) - trunc (y i) d) ≤
      ∑ i ∈ I, w i * (M*(3/4)^d) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (rem i hi).2 (hw i hi).1
  simp_rw [mul_sub] at left
  rw [sum_sub_distrib,← sum_mul,hs] at left
  have right : ∑ i ∈ F, trunc (y i) d ≤ ∑ i ∈ F, loss (y i) :=
    sum_le_sum fun i hi => sub_nonneg.mp (rem i (sub hi)).1
  have bound := polynomial_error hM h
  linarith only [left,right,bound,mul_le_mul_of_nonneg_left tail hM]

/-- The selected occurrences depend only on the input and the chosen
order cutoff. No choice depends on the argument x or the bound M. -/
theorem smooth_round (P : ℕ → Polynomial ℝ)
    (hp : ∀ i ∈ I, (P i).natDegree ≤ 2)
    (hw : Cube I w) (s : ∑ i ∈ I, w i = (p:ℝ))
    (hd : 1 ≤ d) (tail : (p:ℝ)*(3/4)^d ≤ 1) :
    ∃ F ⊆ I, F.card = p ∧
      ∀ x M : ℝ, 0 ≤ M →
      (∀ i ∈ I, 0 ≤ (P i).eval x ∧ (P i).eval x ≤ 3/4 ∧ (P i).eval x ≤ M) →
      ∑ i ∈ I, w i * loss ((P i).eval x) ≤ (∑ i ∈ F, loss ((P i).eval x)) + 14*M := by
  obtain ⟨F,hF,cf,b⟩ := rounded_moments P hp hw s d
  refine ⟨F,hF,cf,?_⟩
  intro x M hM hy
  exact smooth_error (y := fun i => (P i).eval x) hw s hd tail hF hM hy
    (fun t ht => b t ht x M hM hy)

theorem cutoff_exists (p : ℕ) : ∃ d : ℕ, 1 ≤ d ∧ (p:ℝ)*(3/4)^d ≤ 1 := by
  have a : 0 < (p:ℝ)+1 := Nat.cast_add_one_pos p
  obtain ⟨d,h⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr a)
    (by norm_num : (3/4:ℝ) < 1)
  refine ⟨d+1,by omega,?_⟩
  have u := (lt_div_iff₀ a).mp h
  have v := pow_nonneg (by norm_num : (0:ℝ) ≤ 3/4) d
  have b := mul_nonneg (Nat.cast_nonneg p) v
  rw [pow_succ]
  linarith only [u,v,b]

/-- The equal-share form of the rounding statement, for every integer
target size at most the population, including zero and the full list. -/
theorem uniform_round (P : ℕ → Polynomial ℝ)
    (hp : ∀ i ∈ I, (P i).natDegree ≤ 2) (size : p ≤ I.card) :
    ∃ F ⊆ I, F.card = p ∧
      ∀ x M : ℝ, 0 ≤ M →
      (∀ i ∈ I, 0 ≤ (P i).eval x ∧ (P i).eval x ≤ 3/4 ∧ (P i).eval x ≤ M) →
      ((p:ℝ)/I.card) * (∑ i ∈ I, loss ((P i).eval x)) ≤
        (∑ i ∈ F, loss ((P i).eval x)) + 14*M := by
  by_cases z : I.card = 0
  · have p0 : p = 0 := by omega
    have e := card_eq_zero.mp z
    subst p
    subst I
    refine ⟨∅,Subset.rfl,rfl,?_⟩
    intro x M hM _
    simp only [sum_empty,mul_zero,zero_add]
    exact mul_nonneg (by norm_num) hM
  have a : (0:ℝ) < I.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero z)
  let w : ℕ → ℝ := fun _ => (p:ℝ)/I.card
  have c : Cube I w := fun _ _ =>
    ⟨div_nonneg (Nat.cast_nonneg p) a.le,(div_le_one a).mpr (by exact_mod_cast size)⟩
  have v : ∑ i ∈ I, w i = (p:ℝ) := by
    unfold w
    rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ a.ne']
  obtain ⟨d,hd,h⟩ := cutoff_exists p
  obtain ⟨F,hF,Fc,e⟩ := smooth_round P hp c v hd h
  refine ⟨F,hF,Fc,?_⟩
  intro x M hM hy
  rw [mul_sum]
  exact e x M hM hy

end Vanish
end Alignment

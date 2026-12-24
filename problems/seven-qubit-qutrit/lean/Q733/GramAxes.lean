import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! From one real axis per site to a two-sided bound on the complex
single-error Gram spectrum. The Pauli moment certificate is external. -/
namespace Q733.GramAxes
noncomputable section
open Finset
set_option maxHeartbeats 650000

theorem seven_mass (p : Fin 7 → ℝ) (r : ℝ) (hp : ∑ i, p i = r) :
    r^2 - ∑ i, (p i)^2 ≤ (6/7)*r^2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ p (fun _ => (1:ℝ))
  simp [hp] at h
  linarith only [h]

theorem combine {A B l m P Q : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (ha : A^2 ≤ l*P) (hb : B^2 ≤ m*Q) :
    (A+B)^2 ≤ (l+m)*(P+Q) := by
  have h := mul_le_mul ha hb (sq_nonneg _) (mul_nonneg hl hp)
  have k : 2*A*B ≤ l*Q + m*P := by
    by_contra! hn
    have h0 := add_nonneg (mul_nonneg hl hq) (mul_nonneg hm hp)
    have h1 := mul_pos (sub_pos.mpr hn) (show 0 < 2*A*B+(l*Q+m*P) by linarith only [hn,h0])
    nlinarith only [h,sq_nonneg (l*Q-m*P),h1]
  linarith only [ha,hb,k]

theorem aligned {p a z A B : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (ha : 0 ≤ a) (hz : 0 ≤ z) (hid : A^2 ≤ 4*p*(1-p)*a)
    (hpair : B^2 ≤ (12/7)*(1-p)^2*z) :
    (A+B)^2 ≤ 2*a + (12/7)*z := by
  have hl := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hp) (sub_nonneg.mpr hu)
  have hc := combine (A := A) (B := B) hl (sq_nonneg (1-p))
    (show 0 ≤ 2*a by linarith) (show 0 ≤ (12/7)*z by linarith)
    (by linarith only [hid]) (by linarith only [hpair])
  linarith only [hc,mul_nonneg (sq_nonneg p) (show 0 ≤ 2*a+(12/7)*z by linarith)]

theorem real_compression {ρ d q j α β : ℝ} (ha : 0 < α) (hb : 0 < β)
    (hx : β ≤ α) (hd : (ρ-d)*α = j*β) (hq : (ρ-q)*β = j*α)
    (h : d ≤ ρ) : q ≤ d ∧ (ρ-d)*(ρ-q) = j^2 := by
  have hj : 0 ≤ j := nonneg_of_mul_nonneg_left
    (hd ▸ mul_nonneg (sub_nonneg.mpr h) ha.le : 0 ≤ j*β) hb
  constructor
  · have hx1 := mul_le_mul_of_nonneg_left hx hj
    have hx2 := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h)
    exact le_of_mul_le_mul_right (by linarith only [hd,hq,hx1,hx2] : q*β ≤ d*β) hb
  · apply mul_right_cancel₀ (mul_pos ha hb).ne'
    calc
      (ρ-d)*(ρ-q)*(α*β) = ((ρ-d)*α)*((ρ-q)*β) := by ring
      _ = j^2*(α*β) := by rw [hd,hq]; ring

theorem plane_estimate {ι : Type*} (S : Finset ι) (F K : ι → ℝ) (ρ d q g : ℝ)
    (hd : ∑ i ∈ S, F i * K i = d+q)
    (hk : ∑ i ∈ S, (K i)^2 ≤ 2-2*g) :
    2*ρ*(d+q)-2*ρ^2*(1-g) ≤ ∑ i ∈ S, (F i)^2 := by
  have u := sum_le_sum (s := S) (f := fun i => 2*ρ*(F i*K i) - ρ^2*(K i)^2)
    (g := fun i => (F i)^2) (fun i _ => by dsimp only; linarith only [sq_nonneg (F i - ρ*K i)])
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hd] at u
  linarith only [u,mul_le_mul_of_nonneg_left hk (sq_nonneg ρ)]

/-- The two-dimensional real plane of an eigenvector forces either a large
second moment or a large Rayleigh quotient along real directions. -/
theorem spectral_split {ρ d q j g v a : ℝ} (hd : d ≤ ρ)
    (hq : q ≤ d) (hg : 0 ≤ g) (ha : 0 ≤ a)
    (heig : (ρ-d)*(ρ-q) = j^2) (hj : j^2 ≤ a*g)
    (hf : 2*ρ*(d+q)-2*ρ^2*(1-g)+2*a ≤ v) :
    2*ρ^2 ≤ v ∨ ρ^2 ≤ d^2 + 2*a := by
  by_cases h : ρ^2 ≤ d^2+2*a
  · exact Or.inr h
  left
  push_neg at h
  have hv : 0 < ρ-d := by
    apply sub_pos.mpr
    apply lt_of_le_of_ne hd
    intro e
    rw [e] at h
    linarith only [h,ha]
  have hx : 0 < ρ-q := by linarith only [hq,hv]
  have hg0 : 0 < g := by
    apply lt_of_le_of_ne hg
    intro e
    rw [← e, mul_zero] at hj
    linarith only [hj,heig,mul_pos hv hx]
  have h1 : 0 < ρ*g-ρ+q := by
    have h2 : 2*a < 2*ρ*(ρ-d) := by nlinarith only [h,sq_nonneg (ρ-d)]
    have h3 := mul_lt_mul_of_pos_right h2 hg0
    have h4 : (ρ-d)*(ρ-q) < (ρ-d)*(ρ*g) := by linarith only [heig,hj,h3]
    linarith only [lt_of_mul_lt_mul_left h4 hv.le]
  have z := mul_nonneg (show 0 ≤ ρ*g-ρ+d by linarith only [h1,hq]) h1.le
  apply le_of_mul_le_mul_left _ hg0
  linarith only [mul_le_mul_of_nonneg_left hf hg,heig,hj,z]

theorem gram_bound {ρ d v a b c z : ℝ} (htr : v < 1.411)
    (hsplit : 2*ρ^2 ≤ v ∨ ρ^2 ≤ d^2 + 2*c)
    (hreal : d^2 ≤ 2*b + (12/7)*z) (h : a = b+c)
    (haxis : (7/6)*a+z < 5/9) : ρ^2 < 20/21 := by
  rcases hsplit with hv | hv
  · linarith only [htr,hv]
  · linarith only [hreal,haxis,h,hv]

theorem endpoints {u : ℝ} (h : u^2 < 20/21) :
    3/125 < 1+u ∧ 1+u < 247/125 := by
  constructor <;> by_contra! hu <;> nlinarith only [hu,h]

end
end Q733.GramAxes

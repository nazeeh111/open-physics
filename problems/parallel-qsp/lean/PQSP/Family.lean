import PQSP.Bridge

/-! A two-root family. The kth bin may use every degree through the capacity. -/
noncomputable section
namespace PQSP
open Polynomial Finset

def basepoint (w : ℝ) := (1-w)/(1+w)
def base (w : ℝ) : ℝ[X] := C (-(1+w)/2) * (X - C (basepoint w))
def edge : ℝ[X] := C (-(1:ℝ)/2) * (X - C 1)
def family (r b : ℕ) (w : ℝ) : ℝ[X] := ((base w)^r * edge^b)^2

lemma base_relation {w : ℝ} (hw : 1 ≤ w) :
    1 - (basepoint w:ℂ) = -(w:ℂ)*(-1-(basepoint w:ℂ)) := by
  have h : 1+w ≠ 0 := by linarith
  have e : 1-basepoint w = -w*(-1-basepoint w) := by
    unfold basepoint
    field_simp
    ring
  exact_mod_cast e

lemma base_eval {w : ℝ} (hw : 1 ≤ w) (x : ℝ) :
    (base w).eval x = 1-(1+w)*((1+x)/2) := by
  have h : 1+w ≠ 0 := by linarith
  rw [base,eval_mul,eval_sub,eval_X,eval_C,eval_C]
  unfold basepoint; field_simp; ring

lemma edge_eval (x : ℝ) : edge.eval x = 1-((1+x)/2) := by
  simp only [edge,eval_mul,eval_sub,eval_X,eval_C]; ring

lemma family_eval {w : ℝ} (hw : 1 ≤ w) (r b : ℕ) (x : ℝ) :
    (family r b w).eval x = ((1-(1+w)*((1+x)/2))^r*(1-((1+x)/2))^b)^2 := by
  simp only [family,eval_pow,eval_mul,base_eval hw,edge_eval]

lemma family_normalized {w : ℝ} (hw : 1 ≤ w) (r b : ℕ) :
    (family r b w).eval (-1) = 1 := by simp [family_eval hw]

lemma family_degree {w : ℝ} (hw : 1 ≤ w) (r b : ℕ) :
    (family r b w).natDegree = 2*(r+b) := by
  have hb : (base w).natDegree = 1 := by
    rw [base, natDegree_C_mul (by linarith : -(1+w)/2 ≠ 0), natDegree_X_sub_C]
  have he : edge.natDegree = 1 := by
    rw [edge, natDegree_C_mul (by norm_num : -(1:ℝ)/2 ≠ 0),natDegree_X_sub_C]
  have nb : base w ≠ 0 := by intro h; rw [h,natDegree_zero] at hb; contradiction
  have ne : edge ≠ 0 := by intro h; rw [h,natDegree_zero] at he; contradiction
  rw [family,natDegree_pow,natDegree_mul (pow_ne_zero _ nb) (pow_ne_zero _ ne),
      natDegree_pow,natDegree_pow,hb,he,mul_one,mul_one]

lemma family_nonneg {w : ℝ} (hw : 1 ≤ w) (r b : ℕ) (x : ℝ) :
    0 ≤ (family r b w).eval x := by rw [family_eval hw]; exact sq_nonneg _

lemma family_order {w : ℝ} (hw : 1 ≤ w) (r b : ℕ) :
    2*r ≤ rootMultiplicity (basepoint w) (family r b w) := by
  have hn : family r b w ≠ 0 := by
    intro he
    have h := family_normalized hw r b
    rw [he,eval_zero] at h
    exact zero_ne_one h
  apply (le_rootMultiplicity_iff hn).mpr
  rw [family,mul_pow,base,mul_pow,mul_pow, mul_comm 2 r, pow_mul]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

lemma binomial_term {t : ℝ} (hh : 0 ≤ t) (h : t ≤ 1) (r b : ℕ) :
    t^r*(1-t)^b*((r+b).choose r:ℝ) ≤ 1 := by
  have sub : 0 ≤ 1-t := by linarith
  have hu := single_le_sum (s := range (r+b+1))
    (f := fun i => t^i * (1-t)^(r+b-i) * ((r+b).choose i:ℝ))
    (fun _ _ => by positivity) (mem_range.mpr (by omega : r < r+b+1))
  rw [← add_pow, show t + (1-t) = 1 by ring,one_pow] at hu
  dsimp only at hu
  rw [show r+b-r=b by omega] at hu
  exact hu

lemma family_bound {r b : ℕ} {w : ℝ} (hw : 1 ≤ w)
    (hpow : w^r ≤ ((r+b).choose r:ℝ)) (x : ℝ) (hx : |x| ≤ 1) :
    (family r b w).eval x ≤ 1 := by
  rw [family_eval hw,← sq_abs,abs_mul,abs_pow,abs_pow]
  obtain ⟨h0,h1⟩ := abs_le.mp hx
  let t := (1+x)/2
  have hp : 0 ≤ t := by unfold t; linarith
  have hl : t ≤ 1 := by unfold t; linarith
  have hn : 0 ≤ 1-t := by linarith
  change (|1-(1+w)*t|^r * |1-t|^b)^2 ≤ 1
  rw [abs_of_nonneg hn]
  apply pow_le_one₀ (by positivity)
  by_cases he : 0 ≤ 1-(1+w)*t
  · rw [abs_of_nonneg he]
    exact mul_le_one₀ (pow_le_one₀ he (by nlinarith))
      (by positivity) (pow_le_one₀ hn (by linarith))
  · rw [abs_of_neg (not_le.mp he)]
    calc
      _ ≤ (w*t)^r*(1-t)^b := by gcongr <;> nlinarith
      _ = t^r*(1-t)^b*w^r := by rw [mul_pow]; ring
      _ ≤ t^r*(1-t)^b*((r+b).choose r:ℝ) := by gcongr
      _ ≤ 1 := binomial_term hp hl r b

theorem parameter (r b : ℕ) (h : 0 < r) :
    ∃ w : ℝ, 1 ≤ w ∧ w^r = ((r+b).choose r:ℝ) := by
  let c : ℝ := (r+b).choose r
  have h1 : 1 ≤ c := by
    unfold c
    exact_mod_cast (show 1 ≤ (r+b).choose r from Nat.choose_pos (Nat.le_add_right r b))
  have h0 : 0 ≤ c := by linarith
  have hr : (r:ℝ) ≠ 0 := by exact_mod_cast h.ne'
  refine ⟨c^((r:ℝ)⁻¹),Real.one_le_rpow h1 (by positivity),?_⟩
  rw [← Real.rpow_mul_natCast h0, inv_mul_cancel₀ hr, Real.rpow_one]

end PQSP

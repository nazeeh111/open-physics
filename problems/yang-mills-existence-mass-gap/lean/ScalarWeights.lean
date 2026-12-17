import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
Algebraic implications in "Short-distance shear correlations and the
mass support of local scalar fields". The inputs are the analytic estimates,
the charge law and the shell decomposition in the paper.
-/
noncomputable section
namespace ScalarWeights

/-- The vacuum trace coefficient, conservation and forward charge fix the
    polynomial uniquely in the normalization of equation (4.2). -/
theorem form_factor {a b c d m2 : ℝ} (hc : c = -(a + b)) (hd : d = -m2*(a+b))
    (trace : 2*b + 4*c = 0) (charge : a-b=1) :
    a=1/3 ∧ b = -2/3 ∧ c=1/3 ∧ d=m2/3 := by
  have ha : a = 1/3 := by linarith
  have hb : b = -2/3 := by linarith
  have hh : c = 1/3 := by linarith
  refine ⟨ha,hb,hh,?_⟩
  rw [hd,ha,hb]
  ring

/-- A null contraction of degree two gains the square of the boost factor.
    Orthogonal copies in the angular cap exhaust the assumed upper bound. -/
theorem cap_conflict {q a b v : ℝ} (hq : 0 < q)
    (many : a*q^2*(q^2)^2 ≤ v) (upper : v ≤ b*q^4)
    (gap : b < a*q^2) : False := by
  linarith only [many,upper,mul_lt_mul_of_pos_right gap (pow_pos hq 4)]

/-- Each of the two crossing terms retains the same nonzero constant
    coefficient. Four controlled errors cannot cancel the resulting sum. -/
theorem pair_floor {u v e A B C D : ℝ}
    (hu : 0 < u) (hv : u ≤ v) (he : 8*e ≤ u)
    (hA : -e ≤ A) (hB : v/2-e ≤ B) (hC : v/2-e ≤ C) (hD : -e ≤ D) :
    0 < u/2 ∧ u/2 ≤ A+B+C+D := by
  constructor <;> linarith

/-- Two shell volumes, pair amplitude squared and four stress powers. -/
theorem four_scale {E L : ℝ} (hE : 0 < E) (hL : 0 < L) :
    (E^6)^2 * (E^2/L^2)^2 / E^16 = 1/L^4 := by
  field_simp
  ring

theorem powers_conflict {K c L F : ℝ} (hl : 0 < L)
    (lo : c ≤ L^4*F) (hi : L^8*F ≤ K)
    (large : K < c*L^4) : False := by
  linarith only [mul_le_mul_of_nonneg_right lo (pow_nonneg hl.le 4),hi,large]

theorem log_weight {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+2*y)^5 ≤ 16*x^5 + 512*y^5 := by
  have h : 0 ≤ (x-2*y)^2 * (x+2*y) * (15*x^2+20*x*y+60*y^2) := by positivity
  linarith only [h]

theorem margin {ε δ η : ℝ}
    (h : 4096*ε < δ) (hh : η ≤ 4*ε) :
    256*η - δ/2 < -δ/4 := by linarith

theorem tail_domination {ε u v N : ℝ} (he : 0 ≤ ε)
    (hu : 0 ≤ u) (hv : u ≤ v) (small : N ≤ ε*u^4/4) :
    2*N*v - ε*v^5 ≤ -(ε/2)*v^5 := by
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hv 4) he
  have h2 : 4*N ≤ ε*v^4 := by linarith
  linarith only [mul_le_mul_of_nonneg_right h2 (hu.trans hv)]

#print axioms form_factor
#print axioms cap_conflict
#print axioms pair_floor
#print axioms four_scale
#print axioms powers_conflict
#print axioms log_weight
#print axioms margin
#print axioms tail_domination
end ScalarWeights

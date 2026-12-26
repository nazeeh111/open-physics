import CQC.SmallAverage

/-! The ten radial powers are a genuine lower bound, before
quadrature. The same recurrence will also be evaluated on rationals. -/
noncomputable section
namespace CQC.Small
open Set

def poly {K : Type} [Field K] (u : K) : ℕ → K
  | 0 => 0
  | n+1 => poly u n + (u^2)^n/(2*(n:K)+3)

def layer (u s : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => layer u s n + s^(n+1)*(u^2)^n

theorem layer_eq (u s : ℝ) (n : ℕ) :
    layer u s n * (1-s*u^2) = s*(1-(s*u^2)^n) := by
  induction n with
  | zero => simp [layer]
  | succ n ih =>
    rw [layer,add_mul,ih,pow_succ s,pow_succ (s*u^2),mul_pow]
    ring

theorem layer_lower {s u : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hu : u^2 < 1) (n : ℕ) :
    layer u s n ≤ s/(1-s*u^2) := by
  have h := (mul_le_of_le_one_left (sq_nonneg u) hs.2).trans_lt hu
  rw [le_div_iff₀ (sub_pos.mpr h),layer_eq]
  have hp := hs.1
  exact mul_le_of_le_one_right hp (sub_le_self _ (by positivity))

theorem layer_average (u : ℝ) (n : ℕ) :
    Mean (fun s => layer u s n) (poly u n) := by
  induction n with
  | zero => exact mean_const 0
  | succ n ih =>
    apply (ih.add ((mean_power (n+1)).times ((u^2)^n))).replace
    · intro s; rw [layer]
    rw [poly,Nat.cast_add,Nat.cast_one]
    ring

def P (u : ℝ) := poly u 10

theorem poly_mono {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) (n : ℕ) :
    poly u n ≤ poly v n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [poly]
    exact add_le_add ih (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sq_nonneg u) (pow_le_pow_left₀ hu h 2) n) (by positivity))

theorem P_mono {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) : P u ≤ P v :=
  poly_mono hu h 10

theorem P_lower {u : ℝ} (hu : 0 ≤ u) : 1/3 ≤ P u := by
  exact le_trans (by norm_num [P,poly] : 1/3 ≤ P 0) (P_mono le_rfl hu)

theorem P_upper {u : ℝ} (hu : 0 ≤ u) (h : u ≤ 1) : P u ≤ 6/5 :=
  (P_mono hu h).trans (by norm_num [P,poly])

theorem P_half {u : ℝ} (hu : 0 ≤ u) (h : u ≤ 11/20) : P u ≤ (74/100)^2 :=
  (P_mono hu h).trans (by norm_num [P,poly])

end CQC.Small

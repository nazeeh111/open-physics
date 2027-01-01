import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The scalar optimization for mixtures of depolarizing channels

The variable z is a spectral value of the common cost operator. This file
verifies the scalar part of the argument in flags/thresholds.tex. In
particular, the same transition parameter realizes all multipliers in a
finite list. The operator contractions and channel interpretation are
proved in the paper.
-/

noncomputable section
namespace QubitCapacity.Mixture

def n (d : ℝ) := d^2
def L (d : ℝ) := (n d - 2)/d
def s (t : ℝ) := 1-t
def D (d t : ℝ) := 1 + (n d - 1)*t
def h (d t : ℝ) := 1 + (n d - 2)*t
def A (d t : ℝ) := (n d - 1)*t^2

/-- At positive z the rational expression also gives the constant
functions for complete replacement and for the identity. -/
def f (d t z : ℝ) :=
  1 - A d t * (z/(h d t*z + s t*L d^2) + 1/(h d t + s t*z))

def tStar (d : ℝ) := (d-2)/(n d-2)
def low (d t : ℝ) := s t*D d t/h d t
def high (d t : ℝ) := 1 - 2*d*(d+1)*t^2/(d+2+(n d-2)*t)
def gamma (d t : ℝ) := if t ≤ tStar d then low d t else high d t

structure Valid (d t : ℝ) : Prop where
  dim : 2 ≤ d
  lo : 0 ≤ t
  hi : t ≤ 1

variable {d t z κ : ℝ}

theorem n_gt (hd : 2 ≤ d) : 2 < n d := by
  unfold n
  nlinarith

theorem L_pos (hd : 2 ≤ d) : 0 < L d :=
  div_pos (sub_pos.mpr (n_gt hd)) (by linarith)

theorem Valid.h_pos (v : Valid d t) : 0 < h d t :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (sub_pos.mpr (n_gt v.dim)).le v.lo)

theorem Valid.D_pos (v : Valid d t) : 0 < D d t :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (by linarith [n_gt v.dim]) v.lo)

theorem Valid.A_nonneg (v : Valid d t) : 0 ≤ A d t :=
  mul_nonneg (by linarith [n_gt v.dim]) (sq_nonneg _)

theorem Valid.s_nonneg (v : Valid d t) : 0 ≤ s t :=
  sub_nonneg.mpr v.hi

theorem Valid.den (v : Valid d t) (hz : 0 < z) :
    0 < h d t*z + s t*L d^2 ∧ 0 < h d t + s t*z :=
  ⟨add_pos_of_pos_of_nonneg (mul_pos v.h_pos hz)
    (mul_nonneg v.s_nonneg (sq_nonneg _)),
    add_pos_of_pos_of_nonneg v.h_pos (mul_nonneg v.s_nonneg hz.le)⟩

theorem balance (d t : ℝ) : h d t = s t*D d t + A d t := by
  unfold h s D A
  ring

theorem low_eq (v : Valid d t) : low d t = 1 - A d t/h d t := by
  have hh := v.h_pos
  unfold low
  field_simp
  linarith only [balance d t]

theorem high_eq (v : Valid d t) :
    high d t = 1 - 2*A d t/(h d t + s t*L d) := by
  have hd : 0 < d := by linarith [v.dim]
  have hm := sub_pos.mpr (n_gt v.dim)
  have ht := v.lo
  have hx := (v.den (L_pos v.dim)).2
  unfold high
  field_simp
  unfold L h A s n
  field_simp
  ring

theorem at_zero (v : Valid d t) (ht : t < 1) :
    f d t 0 = low d t := by
  have hs : 0 < s t := sub_pos.mpr ht
  have hl := L_pos v.dim
  rw [low_eq v]
  simp [f, div_eq_mul_inv]

theorem at_L (v : Valid d t) : f d t (L d) = high d t := by
  have hl := L_pos v.dim
  obtain ⟨hp, hq⟩ := v.den hl
  rw [high_eq v, f]
  field_simp
  ring

theorem symmetry (v : Valid d t) (hz : 0 < z) :
    f d t (L d^2/z) = f d t z := by
  have hl := L_pos v.dim
  obtain ⟨hp, hq⟩ := v.den hz
  obtain ⟨hu, hw⟩ := v.den (show 0 < L d^2/z by positivity)
  have ha : (L d^2/z)/(h d t*(L d^2/z)+s t*L d^2) = 1/(h d t+s t*z) := by
    rw [div_eq_div_iff hu.ne' hq.ne']
    field_simp
    ring
  have hb : 1/(h d t+s t*(L d^2/z)) = z/(h d t*z+s t*L d^2) := by
    rw [div_eq_div_iff hw.ne' hp.ne']
    field_simp
  unfold f
  rw [ha, hb, add_comm (1/(h d t+s t*z))]

theorem rational_form (v : Valid d t) (hz : 0 < z) :
    let x := z + L d^2/z
    f d t z = 1 - A d t * ((2*h d t + s t*x) /
      (h d t^2 + s t^2*L d^2 + h d t*s t*x)) := by
  have hh := v.h_pos
  have hs := v.s_nonneg
  obtain ⟨hp, hq⟩ := v.den hz
  dsimp only [f]
  have hx : 0 < h d t^2 + s t^2*L d^2 + h d t*s t*(z + L d^2/z) := by
    positivity
  congr 2
  rw [div_add_div _ _ hp.ne' hq.ne', div_eq_div_iff (mul_pos hp hq).ne' hx.ne']
  field_simp
  ring

/-- The sign of h - sL changes at exactly tStar. -/
theorem crossing (hd : 2 ≤ d) (t : ℝ) :
    h d t - s t*L d = (d+1)*(n d-2)/d * (t - tStar d) := by
  have hp : 0 < d := by linarith
  have hm := sub_pos.mpr (n_gt hd)
  unfold tStar h s L
  field_simp
  unfold n
  ring

theorem low_gap (v : Valid d t) (hz : 0 < z) :
    f d t z - low d t =
      A d t*z*(s t*L d - h d t)*(s t*L d + h d t) /
      (h d t*(h d t*z+s t*L d^2)*(h d t+s t*z)) := by
  have hh := v.h_pos
  obtain ⟨hp, hq⟩ := v.den hz
  rw [f, low_eq v]
  field_simp
  ring

theorem high_gap (v : Valid d t) (hz : 0 < z) :
    f d t z - high d t =
      A d t*s t*(h d t - s t*L d)*(z-L d)^2 /
      ((h d t+s t*L d)*(h d t*z+s t*L d^2)*(h d t+s t*z)) := by
  have hc := (v.den (L_pos v.dim)).2
  obtain ⟨hp, hq⟩ := v.den hz
  rw [f, high_eq v]
  field_simp
  ring

theorem low_bound (v : Valid d t) (ht : t ≤ tStar d) (hz : 0 < z) :
    low d t ≤ f d t z := by
  have hd : 0 < d := by linarith [v.dim]
  have hm := sub_pos.mpr (n_gt v.dim)
  have hl := L_pos v.dim
  have hh := v.h_pos
  have hs := v.s_nonneg
  have ha := v.A_nonneg
  have ht' := sub_nonneg.mpr ht
  have hc : 0 ≤ s t*L d - h d t := by
    rw [← neg_sub, crossing v.dim, ← mul_neg, neg_sub]
    positivity
  apply sub_nonneg.mp
  rw [low_gap v hz]
  positivity

theorem high_bound (v : Valid d t) (ht : tStar d ≤ t) (hz : 0 < z) :
    high d t ≤ f d t z := by
  have hd : 0 < d := by linarith [v.dim]
  have hm := sub_pos.mpr (n_gt v.dim)
  have hl := L_pos v.dim
  have hh := v.h_pos
  have hs := v.s_nonneg
  have ha := v.A_nonneg
  have ht' := sub_nonneg.mpr ht
  apply sub_nonneg.mp
  rw [high_gap v hz, crossing v.dim]
  positivity

theorem branches_agree (v : Valid d t) (ht : t = tStar d) :
    high d t = low d t := by
  have he := low_gap v (L_pos v.dim)
  rw [at_L v, ← neg_sub (h d t), crossing v.dim, ht, sub_self] at he
  simpa [ht, sub_eq_zero] using he

/-- One uniform error estimate suffices to control a finite sum
even if the infimum is only approached at infinity. -/
def tail (d t : ℝ) := A d t*s t*L d^2/h d t^2

theorem tail_nonneg (v : Valid d t) : 0 ≤ tail d t :=
  div_nonneg (mul_nonneg (mul_nonneg v.A_nonneg v.s_nonneg) (sq_nonneg _)) (sq_nonneg _)

theorem upper_tail (v : Valid d t) (hz : 0 < z) :
    z*(f d t z - low d t) ≤ tail d t := by
  have hh := v.h_pos
  have ha := v.A_nonneg
  obtain ⟨hp, hq⟩ := v.den hz
  apply sub_nonneg.mp
  rw [show tail d t - z*(f d t z - low d t) =
    A d t*z/(h d t+s t*z) +
    A d t*s t^2*L d^4/(h d t^2*(h d t*z+s t*L d^2)) by
      rw [tail, f, low_eq v]
      field_simp
      ring]
  positivity

theorem approximate {F : ℝ → ℝ} {b C ε : ℝ} (hd : 2 ≤ d) (hc : 0 ≤ C)
    (hb : ∀ z, 0 < z → z*(F z-b) ≤ C) (he : 0 < ε) :
    ∃ z, L d ≤ z ∧ F z < b + ε := by
  let z := L d + C/ε
  have hl := L_pos hd
  have hz : L d ≤ z := le_add_of_nonneg_right (div_nonneg hc he.le)
  have hp := hl.trans_le hz
  have hlt : C < z*ε := by
    unfold z
    rw [add_mul, div_mul_cancel₀ _ he.ne']
    exact lt_add_of_pos_left _ (mul_pos hl he)
  refine ⟨z, hz, ?_⟩
  by_contra hn
  have hle : ε ≤ F z - b := by linarith only [le_of_not_gt hn]
  exact (not_lt.mpr ((mul_le_mul_of_nonneg_left hle hp.le).trans (hb z hp))) hlt

theorem finite_approximation (v : Valid d t) {ε : ℝ} (he : 0 < ε) :
    ∃ z, L d ≤ z ∧ f d t z < low d t + ε :=
  approximate v.dim (tail_nonneg v) (fun _ hz => upper_tail v hz) he

/-- The displayed piecewise value is the greatest lower bound over
finite spectral points in the half-line, including the low branch. -/
theorem sharp (v : Valid d t) (b : ℝ) :
    b ≤ gamma d t ↔ ∀ z, L d ≤ z → b ≤ f d t z := by
  unfold gamma
  split
  next ht =>
    constructor
    · intro hb z hz
      exact hb.trans (low_bound v ht ((L_pos v.dim).trans_le hz))
    · intro hb
      by_contra hn
      obtain ⟨z, hz, hf⟩ := finite_approximation v (sub_pos.mpr (lt_of_not_ge hn))
      linarith only [hb z hz, hf]
  next ht =>
    constructor
    · intro hb z hz
      exact hb.trans (high_bound v (le_of_not_ge ht) ((L_pos v.dim).trans_le hz))
    · intro hb
      rw [← at_L v]
      exact hb _ le_rfl

/-! ## A common transition parameter -/

def zeta (d κ : ℝ) := (n d-2)*(1+(n d-1)*κ)/n d
def slope (d : ℝ) := (n d-2)*(n d-1)/n d
def k0 (d : ℝ) := 1/(d+1)
def receiver (d t κ : ℝ) := t^2/(t+s t*(2+(n d-2)*κ)/n d)
def environment (d t κ : ℝ) := s t*(1+t+κ*D d t)/(1+κ*h d t)
def specB (d t z : ℝ) := A d t/(h d t+s t*z)
def specM (d t z : ℝ) := 1-A d t*z/(h d t*z+s t*L d^2)

theorem spectral_eq (d t z : ℝ) : specM d t z - specB d t z = f d t z := by
  unfold specM specB f
  ring

theorem slope_pos (hd : 2 ≤ d) : 0 < slope d := by
  have hn := n_gt hd
  exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)

theorem k0_pos (hd : 2 ≤ d) : 0 < k0 d :=
  div_pos zero_lt_one (by linarith)

theorem zeta_pos (hd : 2 ≤ d) (hk : 0 < κ) : 0 < zeta d κ := by
  have hn := n_gt hd
  have hp : 0 < n d - 1 := by linarith
  have hm : 0 < n d - 2 := by linarith
  have hn' : 0 < n d := by linarith
  unfold zeta
  positivity

theorem zeta_eq (hd : 2 ≤ d) (κ : ℝ) :
    zeta d κ = L d + slope d*(κ-k0 d) := by
  have hp : 0 < d := by linarith
  unfold zeta L slope k0 n
  field_simp
  ring

theorem zeta_range (hd : 2 ≤ d) :
    L d ≤ z ↔ ∃ κ, k0 d ≤ κ ∧ zeta d κ = z := by
  have hs := slope_pos hd
  constructor
  · intro hz
    refine ⟨k0 d + (z-L d)/slope d, le_add_of_nonneg_right
      (div_nonneg (sub_nonneg.mpr hz) hs.le), ?_⟩
    rw [zeta_eq hd, add_sub_cancel_left, mul_div_cancel₀ _ hs.ne']
    ring
  · rintro ⟨κ, hk, rfl⟩
    rw [zeta_eq hd]
    exact le_add_of_nonneg_right (mul_nonneg hs.le (sub_nonneg.mpr hk))

theorem receiver_eq (v : Valid d t) (hk : 0 < κ) :
    receiver d t κ = specB d t (zeta d κ) := by
  have hn : 0 < n d := by linarith [n_gt v.dim]
  have hm : 0 < n d - 1 := by linarith [n_gt v.dim]
  have he : h d t + s t*zeta d κ =
      (n d-1)*(t+s t*(2+(n d-2)*κ)/n d) := by
    unfold h s zeta
    field_simp
    ring
  have hp := (v.den (zeta_pos v.dim hk)).2
  rw [he] at hp
  have hq := pos_of_mul_pos_right hp hm.le
  rw [receiver, specB, he, A, div_eq_div_iff hq.ne' hp.ne']
  ring

theorem environment_eq (v : Valid d t) (hk : 0 < κ) :
    environment d t κ = specM d t (zeta d κ) := by
  have hd : 0 < d := by linarith [v.dim]
  have hh := v.h_pos
  have hp := (v.den (zeta_pos v.dim hk)).1
  have he : h d t*zeta d κ + s t*L d^2 = slope d*(1+κ*h d t) := by
    unfold zeta slope h s L n
    field_simp
    ring
  have hm : environment d t κ = 1-t^2*(1+(n d-1)*κ)/(1+κ*h d t) := by
    unfold environment
    field_simp
    unfold D h s
    ring
  rw [hm, specM]
  congr 1
  rw [div_eq_div_iff (by positivity) hp.ne', he]
  unfold slope A zeta
  ring

theorem transition (v : Valid d t) (hk : 0 < κ) :
    environment d t κ - receiver d t κ = f d t (zeta d κ) := by
  rw [environment_eq v hk, receiver_eq v hk, spectral_eq]

/-! ## Finite mixtures -/

variable {ι : Type*} (I : Finset ι) (w T : ι → ℝ)

def weighted (d z : ℝ) := ∑ i ∈ I, w i * f d (T i) z

theorem weighted_symmetry (v : ∀ i ∈ I, Valid d (T i)) (hz : 0 < z) :
    weighted I w T d (L d^2/z) = weighted I w T d z := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [symmetry (v i hi) hz]

theorem weighted_transition (v : ∀ i ∈ I, Valid d (T i)) (hk : 0 < κ) :
    (∑ i ∈ I, w i * (environment d (T i) κ - receiver d (T i) κ)) =
      weighted I w T d (zeta d κ) := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [transition (v i hi) hk]

/-- A bound tested on the transition family is equivalent to a bound
on the entire positive spectrum. No multiplier-specific choice of κ
is made when passing from one side to the other. -/
theorem weighted_reduction (hd : 2 ≤ d) (v : ∀ i ∈ I, Valid d (T i)) (b : ℝ) :
    (∀ z, 0 < z → b ≤ weighted I w T d z) ↔
    ∀ κ, k0 d ≤ κ →
      b ≤ ∑ i ∈ I, w i * (environment d (T i) κ - receiver d (T i) κ) := by
  constructor
  · intro hb κ hk
    have hp := (k0_pos hd).trans_le hk
    rw [weighted_transition I w T v hp]
    exact hb _ (zeta_pos hd hp)
  · intro hb z hz
    have hhalf : ∀ z, L d ≤ z → b ≤ weighted I w T d z := by
      intro y hy
      obtain ⟨κ, hk, rfl⟩ := (zeta_range hd).mp hy
      rw [← weighted_transition I w T v ((k0_pos hd).trans_le hk)]
      exact hb κ hk
    by_cases hle : L d ≤ z
    · exact hhalf z hle
    · rw [← weighted_symmetry I w T v hz]
      apply hhalf
      rw [le_div_iff₀ hz, sq]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge hle) (L_pos hd).le

/-- Value at the paired endpoints 0 and infinity. The identity branch
is constant, so the quotient defining the low branch is not used there. -/
def pole (d t : ℝ) := if t = 1 then -1 else low d t
def value (d t z : ℝ) := if z = 0 then pole d t else f d t z

theorem replacement_branch (d z : ℝ) : f d 0 z = 1 := by
  simp [f, A]

theorem identity_branch (hd : 2 ≤ d) (hz : 0 < z) : f d 1 z = -1 := by
  have hn : 0 < n d-1 := by linarith [n_gt hd]
  rw [f, show s 1 = 0 by unfold s; ring,
      show h d 1 = n d-1 by unfold h; ring,
      show A d 1 = n d-1 by unfold A; ring]
  simp only [zero_mul, add_zero]
  field_simp
  ring

theorem value_eq (v : Valid d t) (ht : t < 1) (z : ℝ) : value d t z = f d t z := by
  by_cases hz : z = 0
  · rw [hz, value, if_pos rfl, pole, if_neg ht.ne, at_zero v ht]
  · rw [value, if_neg hz]

theorem pole_tail (v : Valid d t) (hz : 0 < z) :
    z*(f d t z - pole d t) ≤ tail d t := by
  by_cases ht : t = 1
  · subst t
    rw [identity_branch v.dim hz, pole, if_pos rfl, sub_self, mul_zero]
    exact tail_nonneg v
  · rw [pole, if_neg ht]
    exact upper_tail v hz

theorem weighted_approximation (hd : 2 ≤ d) (v : ∀ i ∈ I, Valid d (T i))
    (hw : ∀ i ∈ I, 0 ≤ w i) {ε : ℝ} (he : 0 < ε) :
    ∃ z, L d ≤ z ∧ weighted I w T d z < (∑ i ∈ I, w i*pole d (T i)) + ε := by
  have hc : 0 ≤ ∑ i ∈ I, w i*tail d (T i) :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (tail_nonneg (v i hi)))
  apply approximate hd hc _ he
  intro z hz
  rw [weighted, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_sub, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (pole_tail (v i hi) hz) (hw i hi)

/-- A nonnegative spectral value may be zero, so this version includes
the paired endpoint as well as the finite positive spectrum. -/
theorem weighted_full (hd : 2 ≤ d) (v : ∀ i ∈ I, Valid d (T i))
    (hw : ∀ i ∈ I, 0 ≤ w i) (b : ℝ) :
    (∀ z, 0 ≤ z → b ≤ ∑ i ∈ I, w i * value d (T i) z) ↔
    ∀ κ, k0 d ≤ κ →
      b ≤ ∑ i ∈ I, w i * (environment d (T i) κ - receiver d (T i) κ) := by
  rw [← weighted_reduction I w T hd v]
  constructor
  · intro hb z hz
    simpa only [value, if_neg hz.ne', weighted] using hb z hz.le
  · intro hb z hz
    rcases hz.eq_or_lt with he | hp
    · subst z
      simp [value]
      by_contra hn
      obtain ⟨y, hy, hf⟩ :=
        weighted_approximation I w T hd v hw (sub_pos.mpr (lt_of_not_ge hn))
      linarith only [hb y ((L_pos hd).trans_le hy), hf]
    · simpa only [value, if_neg hp.ne', weighted] using hb z hp

/-- Sum the branch inequalities before taking the minimum. The a j
are the squared components of the common vector in a spectral basis. -/
theorem spectral_bound {τ : Type*} (J : Finset τ) (a Z : τ → ℝ) (b : ℝ)
    (hd : 2 ≤ d) (v : ∀ i ∈ I, Valid d (T i)) (hw : ∀ i ∈ I, 0 ≤ w i)
    (ha : ∀ j ∈ J, 0 ≤ a j) (hz : ∀ j ∈ J, 0 ≤ Z j)
    (hb : ∀ κ, k0 d ≤ κ →
      b ≤ ∑ i ∈ I, w i * (environment d (T i) κ - receiver d (T i) κ)) :
    b*(∑ j ∈ J, a j) ≤ ∑ i ∈ I, w i*(∑ j ∈ J, a j * value d (T i) (Z j)) := by
  have hbound := (weighted_full I w T hd v hw b).mpr hb
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j hj
  have hle := mul_le_mul_of_nonneg_right (hbound _ (hz j hj)) (ha j hj)
  rw [Finset.sum_mul] at hle
  apply le_trans hle
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem qubit_value (v : Valid 2 t) : f 2 t (L 2) = 1 - 6*t^2/(2+t) := by
  have ht := v.lo
  rw [at_L v]
  norm_num [high, n]
  field_simp
  ring

theorem qubit_minimum (v : ∀ i ∈ I, Valid 2 (T i)) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hsum : ∑ i ∈ I, w i = 1) :
    weighted I w T 2 (L 2) = 1 - ∑ i ∈ I, w i * (6*(T i)^2/(2+T i)) ∧
    ∀ z, 0 < z → weighted I w T 2 (L 2) ≤ weighted I w T 2 z := by
  constructor
  · calc
      _ = ∑ i ∈ I, (w i - w i * (6*(T i)^2/(2+T i))) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [qubit_value (v i hi), mul_sub, mul_one]
      _ = _ := by rw [Finset.sum_sub_distrib, hsum]
  · intro z hz
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    rw [at_L (v i hi)]
    apply high_bound (v i hi) _ hz
    simpa [tStar] using (v i hi).lo

theorem qubit_negative (v : ∀ i ∈ I, Valid 2 (T i)) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hsum : ∑ i ∈ I, w i = 1) :
    (∃ z, L 2 ≤ z ∧ weighted I w T 2 z < 0) ↔
      1 < ∑ i ∈ I, w i * (6*(T i)^2/(2+T i)) := by
  obtain ⟨he, hm⟩ := qubit_minimum I w T v hw hsum
  constructor
  · rintro ⟨z, hz, hneg⟩
    have hp := (L_pos (by norm_num : (2:ℝ) ≤ 2)).trans_le hz
    linarith only [hm z hp, he, hneg]
  · intro hlt
    exact ⟨L 2, le_rfl, by linarith only [he, hlt]⟩

def qutrit (z : ℝ) := (20*f 3 (1/9) z + 19*f 3 (1199/1200) z)/39

set_option maxHeartbeats 800000 in
theorem qutrit_values :
    qutrit (L 3) = 539309/1094587650 ∧
    qutrit (zeta 3 1) = 572250797/5455213920000 ∧
    qutrit (zeta 3 2) = -21507528529217/173743554825453600 ∧
    (20*pole 3 (1/9) + 19*pole 3 (1199/1200))/39 = 6278261/12950550 := by
  norm_num [qutrit, f, zeta, pole, low, A, h, s, D, L, n]

theorem qutrit_signs :
    0 < qutrit (L 3) ∧ 0 < qutrit (zeta 3 1) ∧
    L 3 < zeta 3 2 ∧ qutrit (zeta 3 2) < 0 ∧
    0 < (20*pole 3 (1/9) + 19*pole 3 (1199/1200))/39 := by
  obtain ⟨ha, hb, hc, hd⟩ := qutrit_values
  rw [ha, hb, hc, hd]
  norm_num [zeta, L, n]

/-! ## Coefficients in the two quadratic forms -/

def alpha (d t : ℝ) := A d t/(s t*D d t)
def c (d t : ℝ) := s t*L d/((n d-1)*t)
def beta (d t z : ℝ) := s t*z/(n d-1)

theorem receiver_cost (d t W P Z : ℝ) :
    (n d-1)*(t*(W+P)+s t*Z-t^2*P) =
      h d t*W + s t*((n d-1)*Z-(W+P)) + s t*D d t*P := by
  unfold h s D
  ring

theorem coeff_x (v : Valid d t) (hu : t < 1) :
    h d t/(s t*D d t) = 1 + alpha d t := by
  have hs : 0 < s t := sub_pos.mpr hu
  have hd := v.D_pos
  unfold alpha
  field_simp
  linarith only [balance d t]

theorem coeff_xy (v : Valid d t) (ht : 0 < t) (hu : t < 1) :
    -(t*L d/D d t) = -alpha d t*c d t := by
  have hs : 0 < s t := sub_pos.mpr hu
  have hd := v.D_pos
  have hn : 0 < n d-1 := by linarith [n_gt v.dim]
  unfold alpha c A
  field_simp
  ring

theorem alpha_c_sq (v : Valid d t) (ht : 0 < t) (hu : t < 1) :
    alpha d t*c d t^2 = s t*L d^2/((n d-1)*D d t) := by
  have hs : 0 < s t := sub_pos.mpr hu
  have hd := v.D_pos
  have hn : 0 < n d-1 := by linarith [n_gt v.dim]
  unfold alpha c A
  field_simp
  ring

theorem coeff_y (v : Valid d t) (ht : 0 < t) (hu : t < 1) :
    s t*(1-4/n d)-s t*t*L d^2/D d t =
      alpha d t*c d t^2 - s t/(n d-1) := by
  have hd := v.D_pos
  have hn : 0 < n d-1 := by linarith [n_gt v.dim]
  have hn' : 0 < n d := by linarith
  have hp : 0 < d := by linarith [v.dim]
  rw [alpha_c_sq v ht hu]
  field_simp
  unfold L D n
  field_simp
  ring

/-- Cost of the environment test in one eigenspace. -/
def cost (a c b u w : ℝ) := u^2 + a*(u-c*w)^2 + b*w^2
def det (a c b : ℝ) := a*c^2 + (1+a)*b
def response (a c b : ℝ) := (a*c^2+b)/det a c b

theorem det_eq (v : Valid d t) (ht : 0 < t) (hu : t < 1) (z : ℝ) :
    det (alpha d t) (c d t) (beta d t z) =
      (h d t*z+s t*L d^2)/((n d-1)*D d t) := by
  have hs : 0 < s t := sub_pos.mpr hu
  have hd := v.D_pos
  have hn : 0 < n d-1 := by linarith [n_gt v.dim]
  rw [det, alpha_c_sq v ht hu, ← coeff_x v hu, beta]
  field_simp
  ring

theorem det_pos (v : Valid d t) (ht : 0 < t) (hu : t < 1) (hz : 0 ≤ z) :
    0 < det (alpha d t) (c d t) (beta d t z) := by
  rw [det_eq v ht hu]
  have hs : 0 < s t := sub_pos.mpr hu
  have hd := v.D_pos
  have hn : 0 < n d-1 := by linarith [n_gt v.dim]
  have hl := L_pos v.dim
  have hh := v.h_pos
  positivity

theorem response_eq (v : Valid d t) (ht : 0 < t) (hu : t < 1) (hz : 0 ≤ z) :
    response (alpha d t) (c d t) (beta d t z) = specM d t z := by
  have hs : 0 < s t := sub_pos.mpr hu
  have hd := v.D_pos
  have hn : 0 < n d-1 := by linarith [n_gt v.dim]
  have hl := L_pos v.dim
  have hh := v.h_pos
  have hp : 0 < h d t*z+s t*L d^2 := by positivity
  rw [response, det_eq v ht hu, alpha_c_sq v ht hu, beta, specM,
      div_eq_iff (by positivity)]
  field_simp
  rw [balance]
  ring

set_option maxHeartbeats 600000 in
/-- Completing both squares shows that the inverse-matrix entry is
the exact maximum. The second test coordinate is allowed to vary. -/
theorem complete (a c b u w x : ℝ) (hd : 0 < det a c b) :
    response a c b*x^2 - (2*x*u - cost a c b u w) =
      cost a c b (u-response a c b*x) (w-a*c*x/det a c b) := by
  unfold cost response
  field_simp
  unfold det
  ring

theorem environment_max (v : Valid d t) (ht : 0 < t) (hu : t < 1)
    (hz : 0 ≤ z) (x : ℝ) :
    let a := alpha d t
    let m := c d t
    let b := beta d t z
    (∀ u w, 2*x*u-cost a m b u w ≤ specM d t z*x^2) ∧
    ∃ u w, 2*x*u-cost a m b u w = specM d t z*x^2 := by
  dsimp only
  rw [← response_eq v ht hu hz]
  have hd := det_pos v ht hu hz
  constructor
  · intro u w
    apply sub_nonneg.mp
    rw [complete _ _ _ _ _ _ hd]
    have ha := div_nonneg v.A_nonneg (mul_nonneg v.s_nonneg v.D_pos.le)
    have hb : 0 ≤ beta d t z :=
      div_nonneg (mul_nonneg v.s_nonneg hz) (by linarith [n_gt v.dim])
    unfold cost alpha
    positivity
  · refine ⟨response (alpha d t) (c d t) (beta d t z)*x,
      alpha d t*c d t*x/det (alpha d t) (c d t) (beta d t z), ?_⟩
    symm
    apply sub_eq_zero.mp
    rw [complete _ _ _ _ _ _ hd]
    simp [cost]

theorem receiver_max (v : Valid d t) (hz : 0 ≤ z) (x : ℝ) :
    (∀ w, 2*t*x*w-(h d t+s t*z)*w^2/(n d-1) ≤ specB d t z*x^2) ∧
    ∃ w, 2*t*x*w-(h d t+s t*z)*w^2/(n d-1) = specB d t z*x^2 := by
  have hn : 0 < n d-1 := by linarith [n_gt v.dim]
  have hh : 0 < h d t+s t*z :=
    add_pos_of_pos_of_nonneg v.h_pos (mul_nonneg v.s_nonneg hz)
  constructor
  · intro w
    apply sub_nonneg.mp
    rw [show specB d t z*x^2 - (2*t*x*w-(h d t+s t*z)*w^2/(n d-1)) =
      ((h d t+s t*z)*w-(n d-1)*t*x)^2/((n d-1)*(h d t+s t*z)) by
        unfold specB A
        field_simp
        ring]
    exact div_nonneg (sq_nonneg _) (mul_pos hn hh).le
  · refine ⟨(n d-1)*t*x/(h d t+s t*z), ?_⟩
    unfold specB A
    field_simp
    ring

/-! ## The transition family's two scalar score equations -/

def p (d t κ : ℝ) :=
  s t*(s t+κ*D d t)/(d*(1+κ)*(1+κ*h d t))
def q (d t κ : ℝ) :=
  s t*n d*t/(d*(1+κ)*(1+κ*h d t))

theorem backgrounds (m l κ : ℝ) :
    let a := m+κ*l
    let b := l+κ*m
    κ*b+(1-κ^2)*m = a ∧ κ*a+(1-κ^2)*l = b ∧ a+b = (m+l)*(1+κ) := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

theorem score_equations (v : Valid d t) (hk : 0 < κ) :
    let δ := n d*t/D d t
    p d t κ*(d*(1+κ)) + q d t κ*(1-κ^2)/d = s t ∧
    (1+κ-δ)*q d t κ - δ*p d t κ = 0 ∧
    (p d t κ + 2*q d t κ/n d)*(d*(1+κ)) = environment d t κ := by
  have hd : 0 < d := by linarith [v.dim]
  have hn : 0 < n d := by linarith [n_gt v.dim]
  have hh := v.h_pos
  have hp := v.D_pos
  dsimp only [p, q, environment]
  constructor
  · field_simp
    unfold D h s n
    ring
  constructor
  · field_simp
    unfold D s
    ring
  · field_simp
    unfold s
    ring

end QubitCapacity.Mixture

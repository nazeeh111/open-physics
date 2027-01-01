import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unequal Pauli probabilities after visible erasure

Scalar calculations from Section 6 of flags/thresholds.tex. The letters
x, b, c, d are nonnegative amplitudes. Their squares are the probabilities
A, B, C, D. The parameters P, Q, t in the general identities stand for
H, S, τ₀. All comparisons of erasure odds also have a form without
division by the survival probability, valid at total erasure.

The separation proof below uses a direct upper bound by H - 2τ₀.
The operator interpretation of the real columns, the symmetric extension
criterion and the operational implications are in the paper.
-/

noncomputable section
namespace QubitCapacity.PauliFlags

def a (x b c d : ℝ) := x^2 - (b+c+d)^2
def H (x b c d : ℝ) := 2*(x^4+b^4+c^4+d^4)-1
def S (x b c d : ℝ) := 4*(x^2*b^2*c^2 + x^2*b^2*d^2 + x^2*c^2*d^2 + b^2*c^2*d^2)
def tau (x b c d : ℝ) := 4*x*b*c*d
def lam (x b c d : ℝ) := x^2+b^2-(c^2+d^2)
def T (P Q : ℝ) := P+2*Q
def W (P Q t : ℝ) := Q*P+2*t^2
def den (P Q t : ℝ) := Q*P+Q^2+t^2
def theta (P Q t : ℝ) := t*T P Q/W P Q t
def h (P Q t : ℝ) := den P Q t/W P Q t
def r (P Q t : ℝ) := Q*(P^2-4*t^2)/den P Q t

/-- The threshold in erasure odds, including the polygon and low rank cases.
Use amplitudes in descending order. -/
def odds (x b c d : ℝ) :=
  if x ≤ b+c+d then 0 else
  if c = 0 then (x^2-b^2)^2 else r (H x b c d) (S x b c d) (tau x b c d)

structure Outside (x b c d : ℝ) : Prop where
  b0 : 0 ≤ b
  c0 : 0 ≤ c
  d0 : 0 ≤ d
  mass : x^2+b^2+c^2+d^2 = 1
  gap : b+c+d < x

structure Regular (P Q t : ℝ) : Prop where
  t0 : 0 ≤ t
  qpos : 0 < Q
  gap : 2*t < P

variable {x b c d P Q t : ℝ}

/-- Factorization of the symmetric extension test. -/
theorem polygon (mass : x^2+b^2+c^2+d^2 = 1) :
    2*tau x b c d - H x b c d =
      (-x+b+c+d)*(x-b+c+d)*(x+b-c+d)*(x+b+c-d) := by
  unfold tau H
  linear_combination -(x^2+b^2+c^2+d^2+1)*mass

theorem polygon_iff (mass : x^2+b^2+c^2+d^2 = 1)
    (hb : b ≤ x) (hc : c ≤ b) (hd : d ≤ c) (hd0 : 0 ≤ d) :
    H x b c d ≤ 2*tau x b c d ↔ x ≤ b+c+d := by
  rw [← sub_nonneg, polygon mass]
  constructor
  · intro hprod
    by_contra! hx
    exact (not_lt.mpr hprod) (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith))
        (by linarith)) (by linarith))
  · intro hx
    exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (by linarith)) (by linarith)

theorem Outside.x_pos (p : Outside x b c d) : 0 < x := by
  linarith [p.gap, p.b0, p.c0, p.d0]

theorem Outside.a_pos (p : Outside x b c d) : 0 < a x b c d := by
  exact sub_pos.mpr ((sq_lt_sq₀ (by linarith [p.b0, p.c0, p.d0]) p.x_pos.le).mpr p.gap)

theorem Outside.lam_pos (p : Outside x b c d) : 0 < lam x b c d := by
  have ha := p.a_pos
  unfold a at ha
  unfold lam
  nlinarith only [ha, sq_nonneg b, mul_nonneg p.b0 p.c0, mul_nonneg p.b0 p.d0,
    mul_nonneg p.c0 p.d0]

theorem Outside.regular (p : Outside x b c d) (hb : 0 < b) (hc : 0 < c) :
    Regular (H x b c d) (S x b c d) (tau x b c d) := by
  have hx := p.x_pos
  have hd := p.d0
  refine ⟨by unfold tau; positivity, by unfold S; positivity, ?_⟩
  rw [← sub_neg, polygon p.mass]
  have hg := p.gap
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith))
      (by linarith)) (by linarith)

theorem Regular.P_pos (u : Regular P Q t) : 0 < P := by
  linarith [u.t0, u.gap]

theorem Regular.W_pos (u : Regular P Q t) : 0 < W P Q t := by
  have hp := u.P_pos
  have hq := u.qpos
  unfold W
  positivity

theorem Regular.den_pos (u : Regular P Q t) : 0 < den P Q t := by
  have hp := u.P_pos
  have hq := u.qpos
  unfold den
  positivity

theorem Regular.r_pos (u : Regular P Q t) : 0 < r P Q t := by
  have ht := (sq_lt_sq₀ (by linarith [u.t0] : 0 ≤ 2*t) u.P_pos.le).mpr u.gap
  exact div_pos (mul_pos u.qpos (by nlinarith only [ht])) u.den_pos

/-- The loss from the simpler bound has a square factor. -/
theorem Regular.r_le (u : Regular P Q t) : r P Q t ≤ P-2*t := by
  apply (div_le_iff₀ u.den_pos).mpr
  unfold den
  linarith only [mul_nonneg (sub_nonneg.mpr u.gap.le) (sq_nonneg (Q-t))]

theorem separation_identity (mass : x^2+b^2+c^2+d^2 = 1) :
    a x b c d - (H x b c d-2*tau x b c d) =
      a x b c d*((b-c)^2+(b-d)^2+(c-d)^2) + 8*(x-b-c-d)*b*c*d := by
  unfold a H tau
  linear_combination (-(x^2-(b+c+d)^2)-(x^2+b^2+c^2+d^2+1))*mass

/-- Direct strict separation. The last summand is positive for d > 0.
At d = 0 the square (b-d)² is positive. -/
theorem Outside.strict (p : Outside x b c d) (hb : 0 < b) (hc : 0 < c) :
    0 < r (H x b c d) (S x b c d) (tau x b c d) ∧
    r (H x b c d) (S x b c d) (tau x b c d) < a x b c d := by
  have u := p.regular hb hc
  refine ⟨u.r_pos, lt_of_le_of_lt u.r_le ?_⟩
  rw [← sub_pos, separation_identity p.mass]
  have ha := p.a_pos
  have hx : 0 < x-b-c-d := by linarith [p.gap]
  rcases p.d0.eq_or_lt with hd | hd
  · subst d
    simp only [sub_zero, mul_zero, add_zero]
    positivity
  · positivity

theorem rank_two (p : Outside x b 0 0) :
    odds x b 0 0 = (x^2-b^2)^2 ∧ a x b 0 0 = x^2-b^2 ∧
    0 < odds x b 0 0 ∧ (odds x b 0 0 < a x b 0 0 ↔ 0 < b) := by
  have ha := p.a_pos
  have hn := p.mass
  rw [odds, if_neg (not_le.mpr p.gap), if_pos rfl]
  simp only [a, add_zero, ne_eq, zero_pow (by decide : 2 ≠ 0)] at ha hn ⊢
  refine ⟨trivial, trivial, by positivity, ?_⟩
  constructor
  · intro hlt
    rcases p.b0.eq_or_lt with he | he
    · subst b
      simp only [zero_pow (by decide : 2 ≠ 0), add_zero] at hn
      rw [hn] at hlt
      norm_num at hlt
    · exact he
  · intro hb
    have ht : x^2-b^2 < 1 := by nlinarith
    rw [pow_two (x^2-b^2)]
    exact mul_lt_of_lt_one_right ha ht

theorem rank_one : odds 1 0 0 0 = 1 ∧ a 1 0 0 0 = 1 := by
  norm_num [odds, a]

/-- For ordered amplitudes outside the polygon there is exactly one
exception to strict separation, the identity channel. -/
theorem Outside.bounds (p : Outside x b c d) (hbc : c ≤ b) (hcd : d ≤ c) :
    (0 < odds x b c d ∧ odds x b c d < a x b c d ∧ a x b c d < 1) ∨
    (x = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ odds x b c d = 1 ∧ a x b c d = 1) := by
  rcases p.b0.eq_or_lt with hb | hb
  · have hc : c = 0 := by linarith [p.c0]
    have hd : d = 0 := by linarith [p.d0]
    have hx : x = 1 := by nlinarith [p.mass, p.x_pos]
    right
    subst x b c d
    exact ⟨rfl, rfl, rfl, rfl, rank_one⟩
  · left
    have ha : a x b c d < 1 := by
      unfold a
      linarith only [p.mass, pow_pos hb 2, sq_nonneg c, sq_nonneg d, sq_nonneg (b+c+d)]
    rcases p.c0.eq_or_lt with hc | hc
    · have hd : d = 0 := by linarith [p.d0]
      subst c d
      obtain ⟨_,_,hpos,hstrict⟩ := rank_two p
      exact ⟨hpos, hstrict.mpr hb, ha⟩
    · rw [odds, if_neg (not_le.mpr p.gap), if_neg hc.ne']
      exact ⟨(p.strict hb hc).1, (p.strict hb hc).2, ha⟩

theorem odds_threshold (q e : ℝ) (hq : 0 ≤ q) :
    (1-e)*q ≤ e ↔ q/(1+q) ≤ e := by
  rw [div_le_iff₀ (by positivity : 0 < 1+q)]
  constructor <;> intro hq' <;> linarith

theorem odds_survival (q e : ℝ) (he : e < 1) :
    (1-e)*q ≤ e ↔ q ≤ e/(1-e) := by
  rw [le_div_iff₀ (sub_pos.mpr he), mul_comm]

theorem dephrasure (p e : ℝ) :
    0 < (1-e)*(1-2*p)^2-e ↔ e < (1-2*p)^2/(1+(1-2*p)^2) := by
  rw [sub_pos, ← not_le, odds_threshold _ _ (sq_nonneg _), not_le]

/-! ## Coefficients and the two moment identities -/

theorem H_eq (mass : x^2+b^2+c^2+d^2 = 1) :
    H x b c d = lam x b c d ^ 2 - (2*x*b)^2 - (2*c*d)^2 := by
  unfold H lam
  linear_combination (x^2+b^2+c^2+d^2+1)*mass

theorem S_eq (x b c d : ℝ) :
    S x b c d = (c^2+d^2)*(2*x*b)^2 + (x^2+b^2)*(2*c*d)^2 := by
  unfold S
  ring

theorem tau_eq (x b c d : ℝ) : tau x b c d = (2*x*b)*(2*c*d) := by
  unfold tau
  ring

theorem L_eq (mass : x^2+b^2+c^2+d^2 = 1) :
    (2*x*b)^2 - (2*c*d)^2 = lam x b c d - lam x c b d * lam x d b c := by
  unfold lam
  linear_combination (x^2+b^2-(c^2+d^2))*mass

theorem T_eq (mass : x^2+b^2+c^2+d^2 = 1) :
    T (H x b c d) (S x b c d) = lam x b c d * lam x c b d * lam x d b c := by
  rw [T, H_eq mass]
  unfold S lam
  linear_combination -((x^2+b^2-(c^2+d^2))^2-(2*x*b)^2-(2*c*d)^2)*mass

theorem discriminant (P Q t : ℝ) :
    W P Q t ^ 2 - t^2*T P Q ^ 2 = (Q^2-t^2)*(P^2-4*t^2) := by
  unfold W T
  ring

theorem Regular.rh (u : Regular P Q t) : r P Q t * h P Q t = P-2*theta P Q t*t := by
  have hw := u.W_pos
  have hd := u.den_pos
  unfold r h theta
  field_simp
  unfold W T
  ring

theorem Regular.h_sub (u : Regular P Q t) : h P Q t - 1 = (Q^2-t^2)/W P Q t := by
  have hw := u.W_pos
  unfold h
  field_simp
  unfold den W
  ring

theorem Regular.rh_sq (u : Regular P Q t) :
    r P Q t * h P Q t ^ 2 = P-2*theta P Q t*t+(1-theta P Q t ^ 2)*Q := by
  have hw := u.W_pos
  have hd := u.den_pos
  rw [← u.rh]
  suffices r P Q t*h P Q t*(h P Q t-1) = (1-theta P Q t ^ 2)*Q by
    linarith only [this]
  rw [u.h_sub]
  unfold r h theta
  field_simp
  linear_combination -Q * (W P Q t)^2 * discriminant P Q t

theorem Regular.balance (u : Regular P Q t) : 1-2*h P Q t+Q*T P Q/W P Q t = 0 := by
  have hw := u.W_pos
  unfold h
  field_simp
  unfold W den T
  ring

/-- The four rows are in the order 0, i, j, k for distinct nonzero labels. -/
abbrev Col := ℝ × ℝ × ℝ × ℝ
def dot (v w : Col) : ℝ :=
  v.1*w.1 + v.2.1*w.2.1 + v.2.2.1*w.2.2.1 + v.2.2.2*w.2.2.2

def bi (x b c d : ℝ) : Col := (2*x*b^2, 2*b*x^2, 2*c*d^2, 2*d*c^2)
def bj (x b c d : ℝ) : Col := (2*x*c^2, 2*b*d^2, 2*c*x^2, 2*d*b^2)
def common (x b c d : ℝ) : Col := (2*b*c*d, 2*x*c*d, 2*x*b*d, 2*x*b*c)

def w (u v : Col) (z l : ℝ) : Col :=
  ((u.1+z*v.1)/l, (u.2.1+z*v.2.1)/l, (u.2.2.1+z*v.2.2.1)/l, (u.2.2.2+z*v.2.2.2)/l)

theorem link_column (x b c d z l : ℝ) :
    w (bi x b c d) (common x b c d) z l =
      (b*((2*x*b+z*(2*c*d))/l), x*((2*x*b+z*(2*c*d))/l),
       d*((2*c*d+z*(2*x*b))/l), c*((2*c*d+z*(2*x*b))/l)) := by
  simp only [w, bi, common, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem dot_w (u v s : Col) (z l : ℝ) :
    dot s (w u v z l) = (dot s u + z*dot s v)/l := by
  unfold dot w
  ring

theorem dot_ww (u v s : Col) (z l m : ℝ) :
    dot (w u s z l) (w v s z m) =
      (dot u v + z*(dot u s + dot v s) + z^2*dot s s)/(l*m) := by
  simp only [dot, w, div_eq_mul_inv, mul_inv]
  ring

theorem column_products (mass : x^2+b^2+c^2+d^2 = 1) :
    let u := bi x b c d
    let v := bj x b c d
    let s := common x b c d
    let E := (2*x*b)^2 + (2*c*d)^2
    dot (x,b,c,d) u = E ∧
    dot (x,b,c,d) s = 2*tau x b c d ∧
    dot u s = tau x b c d ∧ dot v s = tau x b c d ∧
    dot s s = S x b c d ∧ dot u u = E-S x b c d ∧ dot u v = S x b c d := by
  dsimp only [dot, bi, bj, common, S, tau]
  refine ⟨by ring, by ring, ?_, ?_, by ring, ?_, by ring⟩
  · linear_combination 4*x*b*c*d*mass
  · linear_combination 4*x*b*c*d*mass
  · linear_combination ((2*x*b)^2+(2*c*d)^2)*mass

theorem receiver_products (mass : x^2+b^2+c^2+d^2 = 1) :
    dot (x,b,c,d) (x,b,-c,-d) = lam x b c d ∧
    dot (x,b,-c,-d) (x,b,-c,-d) = 1 ∧
    dot (x,b,-c,-d) (x,-b,c,-d) = lam x d b c := by
  dsimp only [dot, lam]
  exact ⟨by ring, by linear_combination mass, by ring⟩

theorem Regular.gram (u : Regular P Q t) (E l m n : ℝ)
    (hl : 0 < l) (hm : 0 < m) (hE : P = l^2-E) (hT : T P Q = l*m*n) :
    (E+theta P Q t*(2*t))/l + r P Q t*(h P Q t/l) = l ∧
    (E-Q+theta P Q t*(t+t)+theta P Q t^2*Q)/(l*l) + r P Q t*(h P Q t/l)^2 = 1 ∧
    (Q+theta P Q t*(t+t)+theta P Q t^2*Q)/(l*m) +
      r P Q t*(h P Q t/l)*(h P Q t/m) = n := by
  unfold T at hT
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linarith only [hE, u.rh]
  · rw [← pow_two l]
    field_simp
    linarith only [hE, u.rh_sq]
  · field_simp
    linarith only [hT, u.rh_sq]

/-- First moment, diagonal second moment and off-diagonal second moment
for the two displayed columns. Permuting b,c,d gives every ordered pair. -/
theorem Outside.gram (p : Outside x b c d)
    (u : Regular (H x b c d) (S x b c d) (tau x b c d)) :
    let P := H x b c d
    let Q := S x b c d
    let t := tau x b c d
    let l := lam x b c d
    let m := lam x c b d
    let wi := w (bi x b c d) (common x b c d) (theta P Q t) l
    let wj := w (bj x b c d) (common x b c d) (theta P Q t) m
    dot (x,b,c,d) wi + r P Q t*(h P Q t/l) = lam x b c d ∧
    dot wi wi + r P Q t*(h P Q t/l)^2 = 1 ∧
    dot wi wj + r P Q t*(h P Q t/l)*(h P Q t/m) = lam x d b c := by
  have pj : Outside x c b d :=
    ⟨p.c0, p.b0, p.d0, by linarith only [p.mass], by linarith only [p.gap]⟩
  obtain ⟨hu,hv,hs,ht,ha,hb,hc⟩ := column_products p.mass
  dsimp only
  rw [dot_w, dot_ww, dot_ww, hu, hv, hs, ht, ha, hb, hc]
  exact u.gram _ _ _ _ p.lam_pos pj.lam_pos
    (by rw [H_eq p.mass]; ring) (T_eq p.mass)

/-- Orthogonal projection onto the traceless span gives squared norms
1-δ and r+δ in the two complementary subspaces. These are the scalar
first moment, diagonal moment and nonnegative slack for the new column. -/
theorem identity_column {R δ : ℝ} (hr : 0 < R) (hd : 0 ≤ δ) :
    let β := δ/(R+δ)
    (1-δ)+β*(R+δ) = 1 ∧
    (1-δ)+β^2*(R+δ) = 1-R*δ/(R+δ) ∧ 0 ≤ R*δ/(R+δ) := by
  dsimp only
  have hp := add_pos_of_pos_of_nonneg hr hd
  refine ⟨?_, ?_, by positivity⟩
  · rw [div_mul_cancel₀ _ hp.ne']
    ring
  · field_simp
    ring

theorem low_rank_gram {x b : ℝ} (mass : x^2+b^2 = 1) :
    let m := x^2-b^2
    let v : Col := (x,b,0,m)
    let q : Col := (2*b^2*x,2*x^2*b,0,m)
    let s : Col := (0,0,0,1)
    dot v q = 1 ∧ dot v s = m ∧ dot q q = 1 ∧ dot q s = m ∧ dot s s = 1 := by
  dsimp only [dot]
  refine ⟨?_, by ring, ?_, by ring, by ring⟩
  · linear_combination (x^2+b^2+1)*mass
  · linear_combination (x^2+b^2+1+4*x^2*b^2)*mass

/-! ## Contact equations

On the chosen axis l and m are the two link masses, E and G the two
link amplitudes. The eigenvalue is l-m. Both choices i = 1, 2 are
covered without requiring b and c to be in a particular order.
-/

def L (E G : ℝ) := E^2-G^2
def R (l m E G : ℝ) := m*E^2-l*G^2
def mu (P Q t l m E G : ℝ) := T P Q*R l m E G/(W P Q t*(l-m))
def alpha (v : ℝ) := (1-v)/(1+v)

set_option maxHeartbeats 1200000 in
/-- The coefficients Rᵢ/S solve the three normal equations for the projection
of d₀ onto the traceless columns. Its squared norm is 1-δ. This explicit
solution remains valid for rank three, when δ vanishes. -/
theorem projection (mass : x^2+b^2+c^2+d^2 = 1) (hQ : 0 < S x b c d) :
    let Q := S x b c d
    let i := lam x b c d
    let j := lam x c b d
    let k := lam x d b c
    let u := R (x^2+b^2) (c^2+d^2) (2*x*b) (2*c*d)/Q
    let v := R (x^2+c^2) (b^2+d^2) (2*x*c) (2*b*d)/Q
    let w := R (x^2+d^2) (b^2+c^2) (2*x*d) (2*b*c)/Q
    let δ := 4*tau x b c d ^ 2/Q
    u+k*v+j*w = i ∧ k*u+v+i*w = j ∧ j*u+i*v+w = k ∧
      i*u+j*v+k*w = 1-δ ∧ 0 ≤ δ := by
  dsimp only
  refine ⟨?_, ?_, ?_, eq_sub_iff_add_eq.mpr ?_, by positivity⟩
  all_goals
    simp only [← mul_div_assoc, ← add_div]
    apply (div_eq_iff hQ.ne').mpr
  · unfold lam R S
    linear_combination -((c^2+d^2)*(2*x*b)^2-(x^2+b^2)*(2*c*d)^2)*mass
  · unfold lam R S
    linear_combination -((b^2+d^2)*(2*x*c)^2-(x^2+c^2)*(2*b*d)^2)*mass
  · unfold lam R S
    linear_combination -((b^2+c^2)*(2*x*d)^2-(x^2+d^2)*(2*b*c)^2)*mass
  · unfold lam R S tau
    linear_combination 4*(x^2*b^2*c^2+x^2*b^2*d^2+x^2*c^2*d^2+b^2*c^2*d^2)*mass

structure Axis (P Q t l m E G : ℝ) : Prop where
  reg : Regular P Q t
  mass : l+m = 1
  eigen : 0 < l-m
  H_eq : P = (l-m)^2-E^2-G^2
  S_eq : Q = m*E^2+l*G^2
  tau_eq : t = E*G
  T_eq : T P Q = (l-m)*((l-m)-L E G)
  L_pos : 0 < L E G
  R_pos : 0 < R l m E G

theorem Outside.axis (p : Outside x b c d) (hb : 0 < b) (hc : 0 < c) (hd : d ≤ b) :
    Axis (H x b c d) (S x b c d) (tau x b c d)
      (x^2+b^2) (c^2+d^2) (2*x*b) (2*c*d) := by
  have hcx : 0 < x^2-c^2 :=
    sub_pos.mpr ((sq_lt_sq₀ hc.le p.x_pos.le).mpr (by linarith [p.gap, p.d0]))
  have hdb : 0 ≤ b^2-d^2 := sub_nonneg.mpr ((sq_le_sq₀ p.d0 hb.le).mpr hd)
  have hx := p.x_pos
  refine ⟨p.regular hb hc, by linarith only [p.mass], p.lam_pos,
    H_eq p.mass, S_eq _ _ _ _, tau_eq _ _ _ _, ?_, ?_, ?_⟩
  · rw [T_eq p.mass, L, L_eq p.mass]
    unfold lam
    ring
  · rw [show L (2*x*b) (2*c*d) = 4*((x^2-c^2)*b^2+c^2*(b^2-d^2)) by
        unfold L; ring]
    positivity
  · rw [show R (x^2+b^2) (c^2+d^2) (2*x*b) (2*c*d) =
        4*(x^2*c^2*(b^2-d^2)+b^2*d^2*(x^2-c^2)) by unfold R; ring]
    rcases p.d0.eq_or_lt with hd' | hd'
    · subst d
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, sub_zero, add_zero]
      positivity
    · positivity

variable {l m E G : ℝ}

theorem Axis.W_eq (p : Axis P Q t l m E G) :
    W P Q t = (l-m)^2*Q-L E G*R l m E G := by
  rw [W, p.H_eq, p.S_eq, p.tau_eq]
  unfold L R
  linear_combination -2*E^2*G^2*p.mass

theorem Axis.square_gap (p : Axis P Q t l m E G) :
    Q^2-t^2 = L E G*(R l m E G-(l-m)*Q)/2 := by
  have hR : R l m E G-(l-m)*Q = 2*(m^2*E^2-l^2*G^2) := by
    rw [p.S_eq]
    unfold R
    linear_combination -(m*E^2-l*G^2)*p.mass
  rw [hR, p.S_eq, p.tau_eq]
  unfold L
  linear_combination (l+m+1)*E^2*G^2*p.mass

theorem Axis.mu_pos (p : Axis P Q t l m E G) : 0 < mu P Q t l m E G := by
  have ht := add_pos p.reg.P_pos (mul_pos (by norm_num : (0:ℝ) < 2) p.reg.qpos)
  exact div_pos (mul_pos ht p.R_pos) (mul_pos p.reg.W_pos p.eigen)

theorem Axis.mu_balance (p : Axis P Q t l m E G) :
    L E G*(mu P Q t l m E G-1) = 2*(l-m)*(h P Q t-1) := by
  have hp := mul_pos p.reg.W_pos p.eigen
  have hu : mu P Q t l m E G*(W P Q t*(l-m)) = T P Q*R l m E G :=
    div_mul_cancel₀ _ hp.ne'
  have hh : (h P Q t-1)*W P Q t = Q^2-t^2 := by
    rw [p.reg.h_sub, div_mul_cancel₀ _ p.reg.W_pos.ne']
  apply mul_right_cancel₀ hp.ne'
  linear_combination L E G*hu + L E G*R l m E G*p.T_eq -
    L E G*(l-m)*p.W_eq - 2*(l-m)^2*p.square_gap - 2*(l-m)^2*hh

theorem alpha_bounds {v : ℝ} (hv : 0 < v) : -1 < alpha v ∧ alpha v < 1 := by
  unfold alpha
  rw [lt_div_iff₀ (by positivity : 0 < 1+v), div_lt_iff₀ (by positivity : 0 < 1+v)]
  constructor <;> linarith

theorem Axis.alpha_factor (p : Axis P Q t l m E G) :
    ∃ q : ℝ, 0 < q ∧ alpha (mu P Q t l m E G) = (1-h P Q t)*q := by
  have hv := p.mu_pos
  have hl := p.L_pos
  have hd := p.eigen
  refine ⟨2*(l-m)/(L E G*(1+mu P Q t l m E G)), by positivity, ?_⟩
  unfold alpha
  rw [← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination -(1+mu P Q t l m E G)*p.mu_balance

/-- Both contact parameters share the same signed factor. This choice
also works when both vanish, without division by either parameter. -/
theorem witness {u v q₁ q₂ k i j : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hi : 0 < i) (hj : 0 < j) (hq : 0 < q₁) (hs : 0 < q₂)
    (ha : alpha u = k*q₁) (hb : alpha v = k*q₂) :
    ∃ z ξ₁ ξ₂ : ℝ, |z| < 1 ∧ 0 < ξ₁ ∧ 0 < ξ₂ ∧
      z*ξ₂/ξ₁ = alpha u*j/i ∧ z*ξ₁/ξ₂ = alpha v*i/j := by
  have hh := Real.sqrt_pos.mpr hq
  have hh' := Real.sqrt_pos.mpr hs
  refine ⟨k*√q₁*√q₂, i*√q₂, j*√q₁, ?_, by positivity, by positivity, ?_, ?_⟩
  · have hsq : (k*√q₁*√q₂)^2 = alpha u*alpha v := by
      rw [ha, hb, mul_pow, mul_pow, Real.sq_sqrt hq.le, Real.sq_sqrt hs.le]
      ring
    have ha' := abs_lt.mpr (alpha_bounds hu)
    have hb' := abs_lt.mpr (alpha_bounds hv)
    have hab := mul_le_mul_of_nonneg_left hb'.le (abs_nonneg (alpha u))
    rw [mul_one, ← abs_mul, ← hsq, abs_of_nonneg (sq_nonneg _)] at hab
    exact (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mp
      (by rw [sq_abs, one_pow]; exact hab.trans_lt ha')
  · rw [ha, div_eq_div_iff (by positivity) hi.ne']
    linear_combination k*i*j*√q₂ * Real.sq_sqrt hq.le
  · rw [hb, div_eq_div_iff (by positivity) hj.ne']
    linear_combination k*i*j*√q₁ * Real.sq_sqrt hs.le

theorem Axis.receiver (p : Axis P Q t l m E G) {j n : ℝ} (hj : 0 < j)
    (hL : L E G = l-m-j*n) :
    let y := alpha (mu P Q t l m E G)*j/(l-m)
    (l-m)*(h P Q t/(l-m)+y*(h P Q t/j)) = 1+y*n := by
  have hu := p.mu_pos
  have hl := p.eigen
  have hx : (h P Q t-1)*(l-m)+alpha (mu P Q t l m E G)*(h P Q t*(l-m)-j*n) = 0 := by
    unfold alpha
    field_simp
    linear_combination -p.mu_balance + (mu P Q t l m E G-1)*hL
  dsimp only
  field_simp
  linear_combination (l-m)^2*j*hx

theorem Axis.environment (p : Axis P Q t l m E G) :
    let s := alpha (mu P Q t l m E G)
    l-h P Q t+(m-h P Q t)*s+l*G^2*(T P Q/W P Q t)*(1+s) = 0 ∧
    m-h P Q t+(l-h P Q t)*s+m*E^2*(T P Q/W P Q t)*(1+s) = 0 := by
  have hw := p.reg.W_pos
  have hl := p.eigen
  have hu := p.mu_pos
  have ht : (l-m)*(1-alpha (mu P Q t l m E G)) =
      T P Q/W P Q t*R l m E G*(1+alpha (mu P Q t l m E G)) := by
    have hm : mu P Q t l m E G*(W P Q t*(l-m)) = T P Q*R l m E G :=
      div_mul_cancel₀ _ (mul_pos hw hl).ne'
    unfold alpha
    field_simp
    linear_combination 2*(1+mu P Q t l m E G)*hm
  have hs : 1-2*h P Q t+(m*E^2+l*G^2)*(T P Q/W P Q t) = 0 := by
    rw [← p.S_eq, ← mul_div_assoc]
    exact p.reg.balance
  unfold R at ht
  dsimp only
  constructor
  · linear_combination ((1+alpha (mu P Q t l m E G))*(hs+p.mass)+ht)/2
  · linear_combination ((1+alpha (mu P Q t l m E G))*(hs+p.mass)-ht)/2

/-- Real coefficient left after cancellation of the two Pauli phases.
Here x,b,c,d are the amplitudes at g, g⊕i, g⊕j and g⊕3. -/
theorem opposite_links (x b c d z j : ℝ) :
    ((2*x*d)*((2*b*d+z*(2*x*c))/j) + ((2*x*c+z*(2*b*d))/j)*(2*c*b))/2 =
      ((c^2+d^2)*(2*x*b)+z*(x^2+b^2)*(2*c*d))/j := by
  ring

/-- The coefficient in the perturbation is positive. The next equation
is the receiver equation and the last two are the environment equations
on the two link types. The signed ratio y is z ξⱼ / ξᵢ. -/
def Contact (P Q t l m E G j n y : ℝ) : Prop :=
  let i := l-m
  let k := h P Q t/i+y*(h P Q t/j)
  let z := theta P Q t
  0 < k ∧ i*k = 1+y*n ∧
  l*((E+z*G)/i) + y*((m*E+z*l*G)/j) = E*k ∧
  m*((G+z*E)/i) + y*((l*G+z*m*E)/j) = G*k

theorem link_contact {i j y s z v U : ℝ} (hi : 0 < i) (hj : 0 < j)
    (hy : y = s*j/i) (hz : z*G = E*G^2*U)
    (hr : l-v+(m-v)*s+l*G^2*U*(1+s) = 0) :
    l*((E+z*G)/i) + y*((m*E+z*l*G)/j) = E*(v/i+y*(v/j)) := by
  have hm (w : ℝ) : y*(w/j) = s*w/i := by
    rw [hy]
    field_simp
    ring
  rw [hm, hm, show z*l*G = l*(z*G) by ring, hz]
  simp only [div_eq_mul_inv]
  linear_combination E*i⁻¹*hr

theorem Axis.contact (p : Axis P Q t l m E G) {j n : ℝ} (hj : 0 < j)
    (hL : L E G = l-m-j*n) :
    Contact P Q t l m E G j n (alpha (mu P Q t l m E G)*j/(l-m)) := by
  have hi := p.eigen
  have hh := div_pos p.reg.den_pos p.reg.W_pos
  have hz : theta P Q t = E*G*(T P Q/W P Q t) := by
    rw [theta, ← p.tau_eq, mul_div_assoc]
  obtain ⟨h₁,h₂⟩ := p.environment
  refine ⟨?_, p.receiver hj hL, link_contact hi hj rfl ?_ h₁,
    link_contact hi hj rfl ?_ h₂⟩
  · have hp : 0 < 1+alpha (mu P Q t l m E G) := by
      linarith only [(alpha_bounds p.mu_pos).1]
    have he : h P Q t/(l-m)+alpha (mu P Q t l m E G)*j/(l-m)*(h P Q t/j) =
        h P Q t*(1+alpha (mu P Q t l m E G))/(l-m) := by
      field_simp
      ring
    rw [he]
    exact div_pos (mul_pos hh hp) hi
  · rw [hz]
    ring
  · rw [hz]
    ring

/-- The same z and two strictly positive coefficients solve both sets
of scalar equations, including the rank-three boundary d = 0. -/
theorem Outside.attainment (p : Outside x b c d) (hb : 0 < b) (hc : 0 < c)
    (hd : d ≤ b) (hd' : d ≤ c) :
    let P := H x b c d
    let Q := S x b c d
    let t := tau x b c d
    ∃ z ξ₁ ξ₂ : ℝ, |z| < 1 ∧ 0 < ξ₁ ∧ 0 < ξ₂ ∧
      Contact P Q t (x^2+b^2) (c^2+d^2) (2*x*b) (2*c*d)
        (lam x c b d) (lam x d b c) (z*ξ₂/ξ₁) ∧
      Contact P Q t (x^2+c^2) (b^2+d^2) (2*x*c) (2*b*d)
        (lam x b c d) (lam x d b c) (z*ξ₁/ξ₂) := by
  have q : Outside x c b d :=
    ⟨p.c0, p.b0, p.d0, by linarith only [p.mass], by linarith only [p.gap]⟩
  have p₁ := p.axis hb hc hd
  have p₂ := q.axis hc hb hd'
  rw [show H x c b d = H x b c d by unfold H; ring,
      show S x c b d = S x b c d by unfold S; ring,
      show tau x c b d = tau x b c d by unfold tau; ring] at p₂
  obtain ⟨q₁,hq₁,ha⟩ := p₁.alpha_factor
  obtain ⟨q₂,hq₂,hb'⟩ := p₂.alpha_factor
  obtain ⟨z,i,j,hz,hi,hj,hy,hy'⟩ :=
    witness p₁.mu_pos p₂.mu_pos p.lam_pos q.lam_pos hq₁ hq₂ ha hb'
  refine ⟨z,i,j,hz,hi,hj,?_⟩
  rw [hy, hy']
  refine ⟨p₁.contact q.lam_pos (L_eq p.mass), p₂.contact p.lam_pos ?_⟩
  rw [L, L_eq q.mass, show lam x d c b = lam x d b c by unfold lam; ring]
  rfl

/-! ## Scalar feasibility of the antidegradable residual -/

/-- No surviving block dominated by the four masses and satisfying the
polygon bound can have total weight greater than 1-a. -/
theorem residual_bound (mass : x^2+b^2+c^2+d^2 = 1) {u v w s η : ℝ}
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : 0 ≤ s)
    (hb : v ≤ b) (hc : w ≤ c) (hd : s ≤ d)
    (hp : u ≤ (v+w+s)^2) (ht : 1-η ≤ u+v^2+w^2+s^2) :
    a x b c d ≤ η := by
  have hsum : (v+w+s)^2 ≤ (b+c+d)^2 :=
    (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
  unfold a
  linarith only [mass, hp, ht, hsum, (sq_le_sq₀ hv (hv.trans hb)).mpr hb,
    (sq_le_sq₀ hw (hw.trans hc)).mpr hc, (sq_le_sq₀ hs (hs.trans hd)).mpr hd]

theorem Outside.residual (p : Outside x b c d) :
    x^2-a x b c d = (b+c+d)^2 ∧ 0 ≤ 1-a x b c d ∧
    (b+c+d)^2+b^2+c^2+d^2 = 1-a x b c d := by
  unfold a
  refine ⟨by ring, ?_, ?_⟩
  · linarith only [p.mass, sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg (b+c+d)]
  · linarith only [p.mass]

theorem flag_weights (e q : ℝ) (he : e ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hη : (1-e)*q ≤ e) :
    let both := (1-e)*(1-q)
    let one := (1-e)*q
    let neither := e-one
    0 ≤ both ∧ 0 ≤ one ∧ 0 ≤ neither ∧ both+one = 1-e ∧
      both+one+one+neither = 1 := by
  exact ⟨mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hq'),
    mul_nonneg (sub_nonneg.mpr he) hq, sub_nonneg.mpr hη, by ring, by ring⟩

set_option maxHeartbeats 600000 in
/-- With equal nonidentity probabilities the formula reduces to the
depolarizing odds, with multiplier x²-b². -/
theorem symmetric_odds (p : Outside x b b b) (hb : 0 < b) :
    odds x b b b = 6*(x^2-b^2)^2/(2+(x^2-b^2))-1 := by
  have hd := (p.regular hb hb).den_pos
  have ht : 0 < 2+(x^2-b^2) := by
    have hl := p.lam_pos
    unfold lam at hl
    linarith
  rw [odds, if_neg (not_le.mpr p.gap), if_neg hb.ne', r,
    show 6*(x^2-b^2)^2/(2+(x^2-b^2))-1 =
      (6*(x^2-b^2)^2-(2+(x^2-b^2)))/(2+(x^2-b^2)) by
        rw [sub_div, div_self ht.ne'],
    div_eq_div_iff hd.ne' ht.ne']
  unfold den H S
  rw [show tau x b b b ^ 2 = 16*x^2*b^6 by unfold tau; ring,
    show x^4 = (x^2)^2 by ring, show x^2 = 1-3*b^2 by linarith only [p.mass]]
  ring

/-- The rational point checked independently by checks/pauli_flags.py. -/
theorem target :
    let A : ℝ := 15127/20000
    let B := (1-A)/3
    let P := 2*(A^2+3*B^2)-1
    let Q := 4*(3*A*B^2+B^3)
    let t := 4*√(A*B^3)
    r P Q t = 2238629/100317500 ∧ A-9*B = 127/5000 := by
  dsimp only [r, den]
  rw [mul_pow (4:ℝ) (√_) 2, Real.sq_sqrt (by norm_num)]
  norm_num

end QubitCapacity.PauliFlags

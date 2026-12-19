import CQC.HiddenDisk

/-! Algebraic elimination in the directional Hessian. The univariate
normalizations are all positive on the indicated domains. -/

noncomputable section
namespace CQC.Hidden

def av (p d e : ℝ) := (1-p)*d+2*p*e

def xx (p d e : ℝ) := d^2/av p d e
def yy (p d e : ℝ) := d*e/av p d e

def remR (c p b s : ℝ) := f s - c*f b - 4*p*xx p (D s) (E s)
def remS (c p b s : ℝ) :=
  (1-b)*(D s-c*(1-p)*D b)+2*b*(yy p (D s) (E s)-c*(1-p)*E b)

def PositiveTwo (c p b s : ℝ) : Prop :=
  0 < remS c p b s ∧
    4*b*(1-p)*(xx p (D s) (E s)-c*D b)^2 ≤ remR c p b s*remS c p b s

def DiskTest (c : ℝ) : Prop :=
  ∀ p b s : ℝ, 0 ≤ p → p < 1 → 0 < b → b < 1 → s = p+(1-p)*b → PositiveTwo c p b s

theorem av_pos {p d e : ℝ} (h : 0 ≤ p) (h' : p ≤ 1)
    (hd : 0 < d) (he : 0 < e) : 0 < av p d e := by
  unfold av
  rcases h.eq_or_lt with heq|hp
  · rw [← heq]; simpa using hd
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h') hd.le) (by positivity)

theorem reduced_nonneg {R S q Δ v Z : ℝ} (hS : 0 < S) (hq : 0 < q)
    (h : 4*v^2*q*Z^2 ≤ R*S) (w k : ℝ) :
    0 ≤ Δ^2*R*w^2 + 4*Δ*v*q*Z*k*w + q*S*k^2 := by
  apply le_of_mul_le_mul_left _ hS
  linarith only [mul_nonneg hq.le (sq_nonneg (S*k+2*Δ*v*Z*w)),
    mul_le_mul_of_nonneg_right h (sq_nonneg (Δ*w))]

def expanded (M c u v q Δ D E d e a k w : ℝ) :=
  Δ^2*M*w^2 + 4*Δ*(u*D*a+v*(D-c*q*d)*k)*w +
  (Δ*D+2*u^2*E)*a^2 + 4*u*v*E*a*k +
  (Δ*D+2*v^2*E-c*q^2*((1-v^2)*d+2*v^2*e))*k^2

theorem expand_disk {u v s : ℝ} (he : s = u^2+v^2) (hs : s < 1)
    (c a k w : ℝ) :
    (1-s)^2*diskQ c u v a k w =
      expanded (M c u v) c u v ((1-s)/(1-v^2)) (1-s)
        (D s) (E s) (D (v^2)) (E (v^2)) a k w := by
  have h := sub_pos.mpr hs
  have h' : 0 < 1-v^2 := by linarith only [hs,he,sq_nonneg u]
  unfold expanded diskQ firstD secondD fp fpp
  rw [← he]
  field_simp
  ring

set_option maxHeartbeats 700000 in
theorem square_identity (M c u v p D E d e a k w : ℝ)
    (hu : u^2 = p*(1-v^2)) (h : 0 < (1-v^2)*av p D E) :
    let q := 1-p
    let Δ := q*(1-v^2)
    let R := M-4*p*xx p D E
    let S := (1-v^2)*(D-c*q*d)+2*v^2*(yy p D E-c*q*e)
    let Z := xx p D E-c*d
    let N := (1-v^2)*av p D E
    expanded M c u v q Δ D E d e a k w =
      (N*a+2*u*v*E*k+2*Δ*u*D*w)^2/N +
      (Δ^2*R*w^2 + 4*Δ*v*q*Z*k*w + q*S*k^2) := by
  let N := (1-v^2)*av p D E
  have h₁ : N = (1-p)*(1-v^2)*D+2*u^2*E := by
    rw [hu]
    unfold N av
    ring
  have h₂ : N*xx p D E = (1-v^2)*D^2 := by
    unfold xx N
    rw [mul_assoc,mul_div_cancel₀ _ (right_ne_zero_of_mul h.ne')]
  have h₃ : N*yy p D E = (1-v^2)*(D*E) := by
    unfold yy N
    rw [mul_assoc,mul_div_cancel₀ _ (right_ne_zero_of_mul h.ne')]
  have hr : p*N*xx p D E = u^2*D^2 := by rw [hu,mul_assoc p N,h₂]; ring
  have hm : N*(D-c*(1-p)*d) - 2*u^2*E*D = (1-p)*N*(xx p D E-c*d) := by
    linear_combination D*h₁ - (1-p)*h₂
  have hb :
      N*((1-p)*(1-v^2)*D+2*v^2*E-c*(1-p)^2*((1-v^2)*d+2*v^2*e)) - 4*u^2*v^2*E^2 =
        (1-p)*N*((1-v^2)*(D-c*(1-p)*d)+2*v^2*(yy p D E-c*(1-p)*e)) := by
    linear_combination 2*v^2*E*h₁-2*v^2*(1-p)*h₃
  have divide (L K R : ℝ) (he : N*L = K^2+N*R) : L = K^2/N+R := by
    apply (mul_left_cancel₀ (show N ≠ 0 from h.ne'))
    rw [mul_add,mul_div_cancel₀ _ (show N ≠ 0 from h.ne')]
    exact he
  dsimp only
  apply divide
  unfold expanded
  linear_combination 4*((1-p)*(1-v^2))^2*w^2*hr +
    4*(1-p)*(1-v^2)*v*k*w*hm + k^2*hb - N*a^2*h₁

theorem minor_of_disk {c : ℝ} (h : DiskTest c) : MinorTest c := by
  intro u v hv hs a k w
  let p := u^2/(1-v^2)
  let s := u^2+v^2
  have hb : 0 < v^2 := sq_pos_of_ne_zero hv
  have ht : 0 < 1-v^2 := by linarith only [hs,sq_nonneg u]
  have hp : 0 ≤ p := div_nonneg (sq_nonneg u) ht.le
  have hp' : p < 1 := (div_lt_one ht).mpr (by linarith only [hs])
  have hu : u^2 = p*(1-v^2) := by dsimp [p]; field_simp
  have he : s = p+(1-p)*v^2 := by dsimp [s]; linarith only [hu]
  have hq := sub_pos.mpr hp'
  have hl : 0 < s := add_pos_of_nonneg_of_pos (sq_nonneg u) hb
  have hf : 0 < E s := by
    unfold E
    have hd := (strip hl hs).2.2.1
    exact div_pos (by linarith only [hd,mul_pos hl (strip hl hs).1]) (by positivity)
  have hh := mul_pos ht (av_pos hp hp'.le (strip hl hs).1 hf)
  have hh' := h p (v^2) s hp hp' hb (sub_pos.mp ht) he
  have ha : (1-s)/(1-v^2) = 1-p := (div_eq_iff ht.ne').mpr (by linarith only [he])
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (sub_pos.mpr hs))
  rw [mul_zero,expand_disk (show s = u^2+v^2 from rfl) hs,ha]
  rw [show 1-s = (1-p)*(1-v^2) by linarith only [he],
      square_identity (M c u v) c u v p (D s) (E s) (D (v^2)) (E (v^2)) a k w hu hh]
  exact add_nonneg (div_nonneg (sq_nonneg _) hh.le)
    (reduced_nonneg hh'.1 hq hh'.2 w k)

end CQC.Hidden

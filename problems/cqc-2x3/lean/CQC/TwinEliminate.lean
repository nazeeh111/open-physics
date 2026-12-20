import CQC.TwinScores

/-! The complete scalar endpoint elimination for the score inequality.
Coordinates for the last two scores are divided by √r. The first score
is d + r*q. The expression is multiplied by aU, where a = 1/j. -/

noncomputable section
namespace CQC.Twin

def before (a r U b X N ν H δ u d q y z : ℝ) :=
  let k := row (b*X) N y z
  U*firstScore a r U d k q - k^2/3 +
    a*U*(len2 y z-2*row (b*d) (u-ν*d) y z + (H-δ)*u^2-δ*d^2)

def midway (a r U b X N ν j H δ u d y z : ℝ) :=
  let k := row (b*X) N y z
  a*U*(len2 y z-2*row (b*(1-j*X)*d) (u-(ν+N*j)*d) y z) -
    (1/3+r*U*j)*k^2 + a*U*((H-δ)*u^2-(δ+U*j/3)*d^2)

theorem to_midway {a r U j : ℝ} (hj : (a-r*U/3)*j = 1)
    (ha : 0 < a-r*U/3) (hr : 0 < r) (hU : 0 < U)
    (b X N ν H δ u d q y z : ℝ) :
    midway a r U b X N ν j H δ u d y z ≤ before a r U b X N ν H δ u d q y z := by
  have hl := mul_le_mul_of_nonneg_left (first_lower hj ha hr d (row (b*X) N y z) q) hU.le
  simp only [midway,before,row] at *
  linarith only [hl]

theorem from_midway {a r U b X N ν j : ℝ}
    (hp : 0 < a*U-(1/3+r*U*j)*len2 (b*X) N) (hv : 0 ≤ 1/3+r*U*j)
    (H δ u d y z : ℝ) :
    a*U*reduced U b X N ν j
        ((1/3+r*U*j)/(a*U-(1/3+r*U*j)*len2 (b*X) N)) H δ u d ≤
        midway a r U b X N ν j H δ u d y z := by
  have hl := pair_lower hp hv y z (b*(1-j*X)*d) (u-(ν+N*j)*d)
  rw [reduced_eq]
  unfold midway target
  linarith only [hl]

theorem eliminate {a r U b X N ν j : ℝ} (hj : (a-r*U/3)*j = 1)
    (ha : 0 < a-r*U/3) (hr : 0 < r) (hU : 0 < U)
    (hp : 0 < a*U-(1/3+r*U*j)*len2 (b*X) N)
    (H δ u d q y z : ℝ) :
    a*U*reduced U b X N ν j
        ((1/3+r*U*j)/(a*U-(1/3+r*U*j)*len2 (b*X) N)) H δ u d ≤
        before a r U b X N ν H δ u d q y z := by
  have hm : 0 < (a-r*U/3)*j := by rw [hj]; norm_num
  have h₁ : 0 < j := pos_of_mul_pos_right hm ha.le
  have hv : 0 ≤ 1/3+r*U*j := by positivity
  exact (from_midway hp hv _ _ _ _ _ _).trans (to_midway hj ha hr hU _ _ _ _ _ _ _ _ _ _ _)

theorem transform {a r U b X N ν j α : ℝ}
    (ha : a*j = 1) (hs : α^2 = r) (hu : 0 < U)
    (H δ u d q y z : ℝ) :
    let q₀ := d+r*q
    let k := α*b*X*(α*y) + α*N*(α*z)
    let raw := (1-r*U*j/3)*q₀^2-2*(d-j*k)*q₀+(α*y)^2+(α*z)^2-
        2*α*b*d*(α*y)-2*α*(u-ν*d)*(α*z)-j*k^2/(3*U*r)
    0 < r →
    a*U*(raw+d^2+r*((H-δ)*u^2-δ*d^2)) = r*before a r U b X N ν H δ u d q y z := by
  intro q₀ k raw hr
  have hk : k = r*row (b*X) N y z := by
    dsimp only [k,row]
    rw [← hs]
    ring
  have he : (α*y)^2+(α*z)^2-2*α*b*d*(α*y)-2*α*(u-ν*d)*(α*z) =
      r*(len2 y z-2*row (b*d) (u-ν*d) y z) := by
    unfold len2 row
    rw [← hs]
    ring
  have ht : raw = (1-r*U*j/3)*q₀^2-2*(d-j*k)*q₀+
      ((α*y)^2+(α*z)^2-2*α*b*d*(α*y)-2*α*(u-ν*d)*(α*z))-j*k^2/(3*U*r) := by
    dsimp only [raw]
    ring
  rw [ht,he,hk]
  set v := row (b*X) N y z
  have hv : j*(r*v)^2/(3*U*r) = j*r*v^2/(3*U) := by field_simp; ring
  rw [hv]
  unfold before
  change a*U*_ = r*(U*firstScore a r U d v q-v^2/3+a*U*_)
  dsimp only [q₀,firstScore]
  have ht' : a*U*(j*r*v^2/(3*U)) = a*j*r*v^2/3 := by field_simp; ring
  linear_combination (U*(-r*U*(d+r*q)^2/3+2*r*v*(d+r*q))-r*v^2/3)*ha - ht'

end CQC.Twin

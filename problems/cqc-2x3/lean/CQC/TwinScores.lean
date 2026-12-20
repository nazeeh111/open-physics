import CQC.TwinPencil
import Mathlib.Tactic.FieldSimp

/-! Eliminating a scalar score and a pair of scores.
The real parameter b below represents the square root of the variance ratio. -/

noncomputable section
namespace CQC.Twin

def len2 (x y : ℝ) := x^2 + y^2

def row (b c x y : ℝ) := b*x+c*y

theorem pair_identity (T V b c x y e : ℝ) :
    let D := T - V*len2 b c
    D*(T*len2 x y - V*(row b c x y+e)^2) + T*V*e^2 =
    len2 (D*x-V*e*b) (D*y-V*e*c) + V*D*(b*y-c*x)^2 := by
  simp only [len2,row]
  ring

theorem pair_lower {T V b c : ℝ} (h : 0 < T-V*len2 b c)
    (hv : 0 ≤ V) (x y u v : ℝ) :
    -T*len2 u v-T*(V/(T-V*len2 b c))*(row b c u v)^2 ≤
    T*(len2 x y-2*row u v x y)-V*(row b c x y)^2 := by
  let D := T-V*len2 b c
  let e := row b c u v
  have id := pair_identity T V b c (x-u) (y-v) e
  have hp : 0 ≤ D*(T*len2 (x-u) (y-v) - V*(row b c (x-u) (y-v)+e)^2)
      + T*V*e^2 := by
    change 0 ≤ (T-V*len2 b c)*(T*len2 (x-u) (y-v) - V*(row b c (x-u) (y-v)+e)^2) + T*V*e^2
    rw [id]
    unfold len2
    exact add_nonneg (by positivity) (mul_nonneg (mul_nonneg hv h.le) (sq_nonneg _))
  have hd : D ≠ 0 := h.ne'
  apply le_of_mul_le_mul_left _ h
  have hh : (T-V*len2 b c)*(V/(T-V*len2 b c)) = V := mul_div_cancel₀ _ hd
  have ht : T*len2 (x-u) (y-v) = T*(len2 x y-2*row u v x y)+T*len2 u v := by
    unfold row len2
    ring
  have he : row b c (x-u) (y-v)+e = row b c x y := by
    unfold e row
    ring
  rw [ht,he] at hp
  unfold D e at hp
  linear_combination hp - T*(row b c u v)^2 * hh

def firstScore (a r U d k q : ℝ) :=
  a*r*q^2-U/3*(d+r*q)^2+2*(d+r*q)*k

theorem first_identity {a r U j : ℝ} (hj : (a-r*U/3)*j = 1) (d k q : ℝ) :
    firstScore a r U d k q -
      (-a*U*j/3*d^2+2*a*j*d*k-r*j*k^2) =
       (a-r*U/3)*r*(q-j*(U*d/3-k))^2 := by
  unfold firstScore
  linear_combination (U*d^2/3-2*d*k+2*r*q*(U*d/3-k)-r*j*(U*d/3-k)^2) * hj

theorem first_lower {a r U j : ℝ} (hj : (a-r*U/3)*j = 1)
    (ha : 0 < a-r*U/3) (hr : 0 < r) (d k q : ℝ) :
    -a*U*j/3*d^2+2*a*j*d*k-r*j*k^2 ≤ firstScore a r U d k q := by
  rw [← sub_nonneg,first_identity hj]
  positivity

def target (b X N ν j u d : ℝ) :=
  row (b*X) N (b*(1-j*X)*d) (u-(ν+N*j)*d)

theorem target_val (b X N ν j u d : ℝ) :
    target b X N ν j u d =
      (b^2*X-ν*N-j*(b^2*X^2+N^2))*d+N*u := by
  unfold target row
  ring

def reduced (U b X N ν j P H δ u d : ℝ) :=
  (H-1-δ-N^2*P)*u^2 +
   2*(ν+N*j-P*N*(b^2*X-ν*N-j*(b^2*X^2+N^2)))*u*d +
   (-U*j/3-b^2*(1-j*X)^2-(ν+N*j)^2-P*(b^2*X-ν*N-j*(b^2*X^2+N^2))^2-δ)*d^2

theorem reduced_eq (U b X N ν j P H δ u d : ℝ) :
    reduced U b X N ν j P H δ u d =
    (H-δ)*u^2 - (δ+U*j/3)*d^2 -
    len2 (b*(1-j*X)*d) (u-(ν+N*j)*d) - P*(target b X N ν j u d)^2 := by
  rw [target_val]
  unfold reduced len2
  ring

end CQC.Twin

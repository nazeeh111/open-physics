import CQC.TwinPencil
import Mathlib.Tactic.FieldSimp

/-!
Information balances for a product branch. Values here are real entropies
or mutual informations in consistent units. The quantum chain rules, data
processing and the estimate for the plane are supplied as inequalities.
-/
noncomputable section
namespace CQC.Flag

theorem adding_branch {p m W base same label mixed full small : ℝ}
    (hforget : mixed ≤ label + m*same)
    (hfixed : m*same ≤ p*base)
    (hchain : label + m*small = full)
    (hscale : (1-W)*full ≤ m*small) :
    mixed ≤ p*base + W*full := by
  linarith

theorem mixed_balance {p m W base same label mixed full small : ℝ}
    (hm : 0 < m)
    (hforget : mixed ≤ label + m*same)
    (hfixed : same ≤ p/m*base)
    (hchain : label + m*small = full)
    (hscale : (1-W)*full ≤ m*small) :
    mixed ≤ p*base + W*full := by
  apply adding_branch hforget _ hchain hscale
  apply (mul_le_mul_of_nonneg_left hfixed hm.le).trans
  rw [← mul_assoc, mul_div_cancel₀ _ hm.ne']

theorem transfer {p q x z i x₀ z₀ j u v a b : ℝ}
    (hp : 0 ≤ p) (hplane : x₀+z₀ ≤ q)
    (hI : i = p*q+j) (hx : x ≤ p*x₀+a*u) (hz : z ≤ p*z₀+b*v) :
    p*(q-x₀-z₀)+(j-a*u-b*v) ≤ i-x-z ∧ j-a*u-b*v ≤ i-x-z := by
  constructor
  · linarith
  · linarith [mul_le_mul_of_nonneg_left hplane hp]

theorem lower_weights {u v a b c d j : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : c ≤ a) (hb : d ≤ b) (h : a*u+b*v ≤ j) : c*u+d*v ≤ j := by
  exact (add_le_add (mul_le_mul_of_nonneg_right ha hu) (mul_le_mul_of_nonneg_right hb hv)).trans h

theorem segment {u v a b c d j t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : a*u+b*v ≤ j) (h' : c*u+d*v ≤ j) :
    (t*a+(1-t)*c)*u+(t*b+(1-t)*d)*v ≤ j := by
  linarith [mul_le_mul_of_nonneg_left h ht, mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr ht')]

theorem chord {x y u v r s : ℝ} (hu : x < u)
    (hr : x ≤ r) (hr' : r ≤ u)
    (h : u*y-x*v ≤ (y-v)*r+(u-x)*s) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r = t*x+(1-t)*u ∧ t*y+(1-t)*v ≤ s := by
  have g : 0 < u-x := sub_pos.mpr hu
  refine ⟨(u-r)/(u-x), div_nonneg (sub_nonneg.mpr hr') g.le,
    (div_le_one g).mpr (by linarith), ?_, ?_⟩
  · field_simp
    ring
  · have aux : (u-r)/(u-x)*y+(1-(u-r)/(u-x))*v = ((u-r)*y+(r-x)*v)/(u-x) := by
      field_simp
    rw [aux, div_le_iff₀ g]
    linarith

theorem coherence {q g p0 a b m n h : ℝ} (hg : h ≤ q-a-b)
    (hq : q ≤ g) (hx : m-a ≤ p0) (hz : n-b ≤ p0) :
    h-2*p0 ≤ g-m-n := by linarith

theorem excess {q g d x z u v h : ℝ} (hg : h ≤ q-u-v) (hd : d ≤ g-q) :
    h+d-(x-u)-(z-v) ≤ g-x-z := by linarith

theorem off_diagonal (p t : ℝ) (h : t^2 ≤ p*(1-p)) :
    (2*p-1)^2+4*t^2 ≤ 1 := by linarith

theorem example_gap {j x z a : ℝ} (h : z+79/100*x ≤ j)
    (hx : 6/625/2 ≤ x) (ha : a ≤ 78/100) :
    3/62500 ≤ j-z-a*x := by
  have g := mul_le_mul_of_nonneg_right ha (show 0 ≤ x by linarith)
  linarith

theorem example_perturb : 1/200000 < (3:ℝ)/62500-2*(22/2^20) := by norm_num

theorem example_compare : (2:ℝ)^39*63^50 < 31^50*5^39 := by norm_num

end CQC.Flag

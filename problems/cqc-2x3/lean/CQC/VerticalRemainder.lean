import CQC.VerticalTail

/-! The tail of a first difference. The two endpoints are kept
distinct in the algebra, with no division by their difference.
This also gives the correct zero-displacement statement. -/
noncomputable section
namespace CQC.Cover.Vertical
open Finset

def geomTail (n : ℕ) (x : ℝ) := x^n/(1-x)
def tailRate (n : ℕ) (r : ℝ) :=
  (n:ℝ)*r^(n-1)/(1-r)+r^n/(1-r)^2

variable {x y r : ℝ}

theorem geom_remainder (hx : x < 1) (n : ℕ) :
    (1-x)⁻¹ - (∑ i ∈ range n, x^i) = geomTail n x := by
  have hd := sub_pos.mpr hx
  rw [geomTail,eq_div_iff hd.ne',sub_mul,inv_mul_cancel₀ hd.ne']
  linarith only [geom_sum_mul x n]

theorem power_gap (hx : 0 ≤ x) (hy : x ≤ y) (hr : y ≤ r) (n : ℕ) :
    y^n-x^n ≤ (n:ℝ)*r^(n-1)*(y-x) := by
  have hu : (∑ i ∈ range n, y^i*x^(n-1-i)) ≤ (n:ℝ)*r^(n-1) := by
    have h (i : ℕ) (hi : i ∈ range n) : y^i*x^(n-1-i) ≤ r^(n-1) := by
      have h₁ := pow_le_pow_left₀ (hx.trans hy) hr i
      have h₂ := pow_le_pow_left₀ hx (hy.trans hr) (n-1-i)
      have he := mul_le_mul h₁ h₂ (pow_nonneg hx _) (pow_nonneg ((hx.trans hy).trans hr) _)
      have hi' := mem_range.mp hi
      rwa [← pow_add,Nat.add_sub_of_le (by omega : i ≤ n-1)] at he
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum h
  rw [← geom_sum₂_mul y x n]
  exact mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hy)

theorem tail_gap (hx : 0 ≤ x) (hy : x ≤ y) (hr : y ≤ r) (hd : r < 1) (n : ℕ) :
    geomTail n y-geomTail n x ≤ (y-x)*tailRate n r := by
  have hr₀ := (hx.trans hy).trans hr
  have ha := sub_pos.mpr (hy.trans_lt (hr.trans_lt hd))
  have hb := sub_pos.mpr (hr.trans_lt hd)
  have hc := sub_pos.mpr hd
  have hp := sub_nonneg.mpr hy
  have he : geomTail n y-geomTail n x =
      (y^n-x^n)/(1-y) + x^n*(y-x)/((1-y)*(1-x)) := by
    rw [geomTail,geomTail]
    field_simp
    ring
  have h₁ := (div_le_div_of_nonneg_right (power_gap hx hy hr n) hb.le).trans
    (div_le_div_of_nonneg_left (by positivity) hc (by linarith only [hr]))
  have hm : (1-r)^2 ≤ (1-y)*(1-x) := by
    rw [sq]
    exact mul_le_mul (by linarith only [hr]) (by linarith only [hr,hy]) hc.le hb.le
  have h₂ := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hx (hy.trans hr) n) hp) (mul_nonneg hb.le ha.le)).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hc _) hm)
  rw [he,tailRate]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem tail_increment {f g : ℕ → ℝ} {A B : ℝ} (hf : HasSum f A) (hg : HasSum g B)
    (hx : 0 ≤ x) (hy : x ≤ y) (hd : y < 1)
    (hp : ∀ i, 0 ≤ g i-f i) (hu : ∀ i, g i-f i ≤ y^i-x^i) (n : ℕ) :
    0 ≤ (B-partialSum g n)-(A-partialSum f n) ∧
    (B-partialSum g n)-(A-partialSum f n) ≤ geomTail n y-geomTail n x := by
  have he := hg.sub hf
  have ha := hasSum_geometric_of_lt_one hx (hy.trans_lt hd)
  have hb := hasSum_geometric_of_lt_one (hx.trans hy) hd
  have hc := (hb.sub ha).sub he
  have h₀ := he.summable.sum_le_tsum (range n) (fun i _ => hp i)
  have h₁ := hc.summable.sum_le_tsum (range n) (fun i _ => sub_nonneg.mpr (hu i))
  rw [he.tsum_eq,sum_sub_distrib] at h₀
  rw [hc.tsum_eq,sum_sub_distrib,sum_sub_distrib,sum_sub_distrib] at h₁
  rw [partialSum,partialSum,← geom_remainder hd,← geom_remainder (hy.trans_lt hd)]
  constructor
  · linarith only [h₀]
  linarith only [h₁]

end CQC.Cover.Vertical

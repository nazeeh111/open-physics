import CQC.FairBudget

/-! The mixed term is controlled even when both readouts are fair.
This module takes the two operator estimates and the three-dimensional
column alternative as hypotheses. Variables u and v denote commutator
norms and p the weighted length of a Jordan product. -/
noncomputable section
namespace CQC.Cover.Rigidity
set_option maxHeartbeats 1600000

theorem bound_price {m e v s u h p L : ℝ}
    (hl : 0 ≤ L) (hu : 0 ≤ u) (hv : 0 ≤ v) (he : 0 ≤ e)
    (hh : 0 ≤ h) (hm : 0 ≤ m) (hp : 0 ≤ p)
    (hm' : m ≤ 9/2*L) (he' : e ≤ 7/4*L)
    (hv' : v ≤ 3*L) (hu' : u ≤ 3*L) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hh' : h ≤ 6/5)
    (test : p^2 ≤ (m + h*e + s*u)*p + (s*u)*h*(e+v)/2) :
    p ≤ 15 * L := by
  have k := FairBound.price hm he hh hv (mul_nonneg hs hu) hp test
  linarith only [k, hl, hm', he', hv', hu',
    mul_le_mul_of_nonneg_right hh' he, mul_le_mul_of_nonneg_right hh' hv,
    mul_le_mul_of_nonneg_right hs' hu]

theorem product_step {a b z h q u v p L : ℝ}
    (hl : 0 ≤ L) (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h0 : z*a ≤ L) (hh : h ≤ 6/5) (hq : q ≤ 1) (hb : b ≤ 2*q)
    (hu' : u ≤ 3*L) (hv' : v ≤ 3*L) (hp : p ≤ 15*L)
    (alt : q ≤ z ∨ a*q ≤ 375*q*u + 42*p + 17*h*v) :
    a*b ≤ 4000 * L := by
  have h1 := mul_le_mul_of_nonneg_left hb ha
  rcases alt with h | h
  · linarith only [h1,h0,hl,mul_le_mul_of_nonneg_right h ha]
  linarith only [h1,h,hl,hp,hv',hu',mul_le_mul_of_nonneg_right hh hv,
    mul_le_mul_of_nonneg_right hq hu]

theorem odd_cost {x b d f L m : ℝ}
    (hl : 0 ≤ L) (hd : 0 ≤ d)
    (hs : x ≤ 1/5) (he : x*b ≤ L) (hd' : d ≤ 7/4*L) (hf : f ≤ 3*L)
    (h : m ≤ f+21/20*x*(b+d)) :
    m ≤ 9/2 * L := by
  linarith only [h,he,hd',hf,hl,mul_le_mul_of_nonneg_right hs hd]

theorem small_variances {g r a b L : ℝ}
    (h : r/4000 ≤ g) (he : L^2 = g+r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : a*b ≤ 4000*L) :
    a^2*b^2 ≤ 64016000000 * g := by
  have hh := pow_le_pow_left₀ (mul_nonneg ha hb) hp 2
  rw [mul_pow,mul_pow,he] at hh
  linarith only [hh,h]

theorem small_product {g a b i j : ℝ}
    (hj : 0 ≤ j) (hg : 0 ≤ g)
    (hp : a^2*b^2 ≤ 64016000000 * g)
    (hi : i ≤ 25/24*a^2) (hz : j ≤ 25/24*b^2) :
    i*j ≤ 100000000000 * g := by
  have h1 := mul_le_mul_of_nonneg_right hi hj
  have h2 := mul_le_mul_of_nonneg_left hz (sq_nonneg a)
  linarith only [hg,hp,h1,h2]

theorem product_bridge {m n g r : ℝ}
    (hm : m ≤ 50*r) (hn : n ≤ 1) (hm0 : 0 ≤ m)
    (h : r/100000000000000 ≤ g) :
    m*n ≤ 5000000000000000 * g := by
  linarith only [hm,h,mul_le_mul_of_nonneg_left hn hm0]

end CQC.Cover.Rigidity
#print axioms CQC.Cover.Rigidity.bound_price
#print axioms CQC.Cover.Rigidity.product_step
#print axioms CQC.Cover.Rigidity.odd_cost
#print axioms CQC.Cover.Rigidity.small_variances
#print axioms CQC.Cover.Rigidity.small_product
#print axioms CQC.Cover.Rigidity.product_bridge

import Q733.GramAxes

/-!
Bounds for the marginal polytope of seven signs.

The classification of the facets, the Gram bounds, the construction of the
moment functionals and their computed coefficient bounds are inputs. The
last part works directly with a family of 128 outcomes and 28 statistics.
-/
namespace Q733.PairMarginals
noncomputable section
open Finset
set_option maxHeartbeats 1800000

def eps : ℝ := 1 / 250000000

theorem eps_range : 0 < eps ∧ eps < 1 := by norm_num [eps]

theorem facet_energy {s n t w : ℝ} (hs : 0 < s) (hn : 0 ≤ n)
    (hr : 24*n ≤ 41*s^2) (hw : 9*w ≤ 5) (hc : t^2 ≤ n*w) :
    s/50 < s+t := by
  by_contra! h
  have hh : 0 ≤ -t-49/50*s := by linarith only [h]
  have hp : 0 ≤ -t+49/50*s := by linarith only [h, hs]
  linarith only [mul_nonneg hh hp, hc, mul_le_mul_of_nonneg_left hw hn, hr, sq_pos_of_pos hs]

theorem long_square {d e : ℝ} (hd : 11 ≤ d) (he : d < 10*e) :
    eps * (d-1) < e-1 := by
  unfold eps
  linarith only [hd, he]

theorem heavy_lower {x t g : ℝ} (h : 7 < g) (hg : g = 6*x-2+72*t) :
    3/2-12*t < x := by linarith only [h, hg]

theorem heavy_reference {x y t : ℝ} (ht : t ≤ eps)
    (hx : 3/2-12*t < x) (hy : y = 2*x-4+4*t) :
    5/9 < 7*x^2/34+y^2/10 := by
  unfold eps at ht
  linarith only [ht,hx,hy,sq_nonneg (x-3/2),sq_nonneg (y+1)]

theorem squared_upper {z a : ℝ} (ha : 0 < a) (h : z^2 ≤ a^2) :
    z ≤ a := by
  by_contra! h'
  have hp : 0 < z+a := by linarith only [ha,h']
  linarith only [mul_pos (sub_pos.mpr h') hp, h]

theorem heavy_exterior {x t q z : ℝ} (hq : q ≤ t)
    (hx : 3/2-12*t < x) (hz : 15*z^2 ≤ q)
    (h : -(58074*z + (4*58074+40)*q) ≤ 5-4*x) : eps < t := by
  by_contra! ht
  unfold eps at ht
  have hv : 58074*z ≤ 95/100 := by
    apply squared_upper (by norm_num)
    linarith only [hz,hq,ht]
  linarith only [h,hv,hq,hx,ht]

theorem weighted_truncation {x x₀ T η q : ℝ}
    (hT : T ≤ 1) (hX : x-x₀ ≤ 10*q) (h : -η ≤ 5*T-4*x₀) :
    -(η+40*q) ≤ 5-4*x := by linarith only [hT,hX,h]

theorem cube_lower {q : ℝ} (h : q ≤ 1) : 1-3*q ≤ (1-q)^3 := by
  have t : 0 ≤ 3-q := by linarith only [h]
  linarith only [mul_nonneg (sq_nonneg q) t]

/-- The numbers r and s are rational upper bounds on the two square roots. -/
theorem residual_gap {q x y L a b c r s : ℝ}
    (hq : 0 ≤ q) (hx : 9*L*x^2 ≤ a^2) (hy : 3*L*y^2 ≤ 2*q*b^2)
    (ht : (1-q)^3 ≤ x+y+4*c*q)
    (hL : 0 < L) (hr : 0 < r) (hs : 0 < s)
    (ha : a^2 ≤ 9*L*r^2) (hb : 2*eps*b^2 ≤ 3*L*s^2)
    (hc : c ≤ 132000) (hadd : r+s ≤ 96/100) : eps < q := by
  by_contra! he
  have xr : x ≤ r := by
    apply squared_upper hr
    exact le_of_mul_le_mul_left (hx.trans ha) (by linarith only [hL] : 0 < 9*L)
  have ys : y ≤ s := by
    apply squared_upper hs
    have hq' : 2*q*b^2 ≤ 2*eps*b^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) (sq_nonneg b)
    exact le_of_mul_le_mul_left (hy.trans (hq'.trans hb)) (by linarith only [hL] : 0 < 3*L)
  have hcq := mul_le_mul_of_nonneg_right hc hq
  have low := cube_lower (he.trans eps_range.2.le)
  unfold eps at he
  linarith only [low,he,ht,xr,ys,hcq,hadd]

theorem layer_3 {q x y : ℝ} (hq : 0 ≤ q)
    (hx : 9*96*x^2 ≤ 5^2) (hy : 3*96*y^2 ≤ 2*q*125000^2)
    (ht : (1-q)^3 ≤ x+y+4*129000*q) : eps < q := by
  exact residual_gap (L := 96) (a := 5) (b := 125000) (c := 129000)
    (r := 18/100) (s := 66/100) hq hx hy ht
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [eps]) (by norm_num) (by norm_num)

theorem layer_4 {q x y : ℝ} (hq : 0 ≤ q)
    (hx : 9*32*x^2 ≤ 13^2) (hy : 3*32*y^2 ≤ 2*q*20200^2)
    (ht : (1-q)^3 ≤ x+y+4*30000*q) : eps < q := by
  exact residual_gap (L := 32) (a := 13) (b := 20200) (c := 30000)
    (r := 77/100) (s := 19/100) hq hx hy ht
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [eps]) (by norm_num) (by norm_num)

theorem layer_5 {q x y : ℝ} (hq : 0 ≤ q)
    (hx : 9*80*x^2 ≤ 4^2) (hy : 3*80*y^2 ≤ 2*q*98500^2)
    (ht : (1-q)^3 ≤ x+y+4*114000*q) : eps < q := by
  exact residual_gap (L := 80) (a := 4) (b := 98500) (c := 114000)
    (r := 15/100) (s := 57/100) hq hx hy ht
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [eps]) (by norm_num) (by norm_num)

theorem layer_6 {q x y : ℝ} (hq : 0 ≤ q)
    (hx : 9*30*x^2 ≤ 12^2) (hy : 3*30*y^2 ≤ 2*q*22000^2)
    (ht : (1-q)^3 ≤ x+y+4*36000*q) : eps < q := by
  exact residual_gap (L := 30) (a := 12) (b := 22000) (c := 36000)
    (r := 74/100) (s := 21/100) hq hx hy ht
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [eps]) (by norm_num) (by norm_num)

theorem layer_7 {q x y : ℝ} (hq : 0 ≤ q)
    (hx : 9*70*x^2 ≤ 4^2) (hy : 3*70*y^2 ≤ 2*q*72200^2)
    (ht : (1-q)^3 ≤ x+y+4*132000*q) : eps < q := by
  exact residual_gap (L := 70) (a := 4) (b := 72200) (c := 132000)
    (r := 16/100) (s := 45/100) hq hx hy ht
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [eps]) (by norm_num) (by norm_num)

theorem ordinary_facet {q d h : ℝ} (hq : eps < q) (hd : d ≤ 9)
    (hh : 8*q ≤ h-1) : eps*(d-1) < h-1 := by
  unfold eps at *
  linarith only [hq,hd,hh]

theorem omitted_probability {t m p : ℝ} (ht : 0 < t) (hm : 0 < m)
    (hp : m*p ≤ t) (h : t ≤ 24*p) : 0 < p ∧ p ≤ t/m := by
  constructor
  · linarith only [ht,h]
  · exact (le_div_iff₀ hm).mpr (by linarith only [hp])

theorem trace_cost {q u v : ℝ} (hq : 0 ≤ q) (hu : u ≤ q/3)
    (hu₀ : 0 ≤ u) (hv : v^2 ≤ q^2) : 12*u^2 + 3*v^2 ≤ 16*q^2 := by
  have t : 0 ≤ q/3+u := by linarith only [hu₀,hq]
  linarith only [mul_nonneg (sub_nonneg.mpr hu) t, hv, sq_nonneg q]

/-- Add the classical part and the trace of the positive terms left on
one or two qubits after subtracting the ground energy. -/
theorem energy_gap {a b u v : ℝ} (hb : 0 ≤ b)
    (hu : eps * a ≤ u) (hv : 52/1000 * b ≤ v) :
    eps * (a+b) ≤ u+v := by
  unfold eps at *
  linarith only [hu,hv,hb]

theorem no_ground_word {a u : ℝ} (ha : 0 < a) (hu : eps*a ≤ u) :
    0 < u := (mul_pos eps_range.1 ha).trans_le hu

theorem residual_square {a b e : ℝ} (he : 0 ≤ e)
    (ha : a^2 ≤ 41/24 * e) (hb : 9*b^2 ≤ 5*e) :
    a^2*b^2 ≤ (205/216)*e^2 := by
  have m := mul_le_mul ha hb (by linarith only [sq_nonneg b])
    (by linarith only [he] : 0 ≤ 41/24*e)
  linarith only [m]

abbrev Law := Fin 128 → ℝ
abbrev Point := Fin 28 → ℝ

def stat (p : Law) (f : Law) : ℝ := ∑ i, p i*f i

theorem expectation_congr (p q : Law) (v : Fin 28 → Law) (c : Point) (b : ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (h : ∀ j, stat p (v j) = stat q (v j)) :
    stat p (fun i => b + ∑ j, c j*v j i) = stat q (fun i => b + ∑ j, c j*v j i) := by
  have lin (r : Law) (hr : ∑ i, r i = 1) :
      stat r (fun i => b + ∑ j, c j*v j i) = b + ∑ j, c j * stat r (v j) := by
    unfold stat
    simp only [mul_add, sum_add_distrib, mul_sum]
    rw [← sum_mul, hr, one_mul, sum_comm (f := fun i j => r i * (c j * v j i))]
    apply congrArg (b + ·)
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    ring
  rw [lin p hp,lin q hq]
  simp_rw [h]

theorem lower_expectation (p f : Law) (hp : ∀ i, eps/128 ≤ p i)
    (hf : ∀ i, 0 ≤ f i) : eps/128 * ∑ i, f i ≤ stat p f := by
  unfold stat
  rw [mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hp i) (hf i)

/-- A classical law that realizes the inwardly rescaled statistics. -/
theorem mix (p : Law) (v : Fin 28 → Law) (m : Point)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hb : ∀ j, ∑ i, v j i = 0)
    (hm : ∀ j, (1-eps)*stat p (v j) = m j) :
    ∃ q : Law, (∀ i, eps/128 ≤ q i) ∧ (∑ i, q i = 1) ∧
      ∀ j, stat q (v j) = m j := by
  refine ⟨fun i => eps/128 + (1-eps)*p i, ?_, ?_, ?_⟩
  · intro i
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr eps_range.2.le) (hp i))
  · rw [sum_add_distrib, ← mul_sum, ht]
    simp [eps]
    norm_num
  · intro j
    unfold stat
    simp only [add_mul, mul_assoc, sum_add_distrib]
    rw [← mul_sum, hb j, ← mul_sum, mul_zero, zero_add]
    exact hm j

/-- The facet description and each positive slack are explicit hypotheses. -/
theorem from_facets {ι : Type*} (m : Point) (v : Fin 28 → Law)
    (s : ι → ℝ) (a : ι → Point)
    (hb : ∀ j, ∑ i, v j i = 0)
    (hcomplete : ∀ z : Point, (∀ f, 0 ≤ s f + ∑ j, a f j*z j) →
      ∃ p : Law, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ ∀ j, stat p (v j) = z j)
    (hslack : ∀ f, eps*s f ≤ s f + ∑ j, a f j*m j) :
    ∃ q : Law, (∀ i, eps/128 ≤ q i) ∧ (∑ i, q i = 1) ∧
      ∀ j, stat q (v j) = m j := by
  let z : Point := fun j => (250000000/249999999)*m j
  have hz : ∀ f, 0 ≤ s f + ∑ j, a f j*z j := by
    intro f
    change 0 ≤ s f + ∑ j, a f j*((250000000/249999999)*m j)
    simp_rw [mul_left_comm (a f _) (250000000/249999999 : ℝ)]
    rw [← mul_sum]
    have u := hslack f
    unfold eps at u
    linarith only [u]
  obtain ⟨p,hp,ht,hm⟩ := hcomplete z hz
  apply mix p v m hp ht hb
  intro j
  rw [hm j]
  dsimp [z,eps]
  ring

end
end Q733.PairMarginals

import Cloning.Growth

/-!
# Bounds for rounding a Schmidt list and checking a spectral table

These statements concern the scalar comparisons and error estimates.
The construction of the tables, their positivity and the identification
of the data of a quantum strategy are separate parts of the proof.
-/

namespace Cloning.Levels
noncomputable section

theorem logPrice {x : ℝ} :
    (5/3)*x^2 ≤ 2+x^2+x^4/12 := by
  linarith only [sq_nonneg (x^2-4)]

theorem variance {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (z-a)*(b-z) ≤ z^2*(b-a)^2/(4*a*b) := by
  rw [le_div_iff₀ (by positivity : 0 < 4*a*b)]
  linarith only [sq_nonneg ((a+b)*z-2*a*b)]

theorem roundingBudget {r d : ℝ} (hr : 0 < r)
    (hd : d ≤ ((13/8)^2+1/3)/r) : d ≤ 3/r := by
  exact le_trans hd (div_le_div_of_nonneg_right (by norm_num) hr.le)

theorem envelope {k x y d e g C : ℝ} (hk : 4 ≤ k)
    (eq : (1+d)*y = x+e+g) (hd : 0 ≤ d) (hC : 0 ≤ C) (hy : |y| ≤ C)
    (hv : d ≤ 3/(k-1)) (he : |e| ≤ 3*C/(2*(k-1))) (hg : |g| ≤ d*C) :
    |x-y| ≤ 10*C/k := by
  have hk' : 0 < k-1 := by linarith
  have h : |x-y| ≤ 3*C/(2*(k-1)) + 2*(3/(k-1))*C := by
    rw [abs_le] at hy he hg ⊢
    have t := mul_le_mul_of_nonneg_right hv hC
    constructor <;> linarith only [eq, he.1, he.2, hg.1, hg.2,
      mul_le_mul_of_nonneg_left hy.1 hd, mul_le_mul_of_nonneg_left hy.2 hd, t]
  refine h.trans ?_
  have kp : 0 < k := by linarith
  have ha : 3*C/(2*(k-1)) + 2*(3/(k-1))*C = 15*C/(2*(k-1)) := by
    field_simp
    ring
  rw [ha, div_le_div_iff₀ (by positivity : 0 < 2*(k-1)) kp]
  linarith only [mul_le_mul_of_nonneg_right hk hC]

theorem oneSided {k x y d e g C : ℝ} (hk : 4 ≤ k)
    (eq : (1+d)*y = x+e+g) (hd : 0 ≤ d) (hC : 0 ≤ C) (hy : y ≤ C)
    (hv : d ≤ 3/(k-1)) (he : |e| ≤ 3*C/(2*(k-1))) (hg : 0 ≤ g) :
    x-y ≤ 6*C/k := by
  have hk' : 0 < k-1 := by linarith
  have h : x-y ≤ 3*C/(2*(k-1)) + (3/(k-1))*C := by
    linarith only [eq, (abs_le.mp he).1, hg, mul_le_mul_of_nonneg_left hy hd,
      mul_le_mul_of_nonneg_right hv hC]
  refine h.trans ?_
  have kp : 0 < k := by linarith
  have ha : 3*C/(2*(k-1)) + (3/(k-1))*C = 9*C/(2*(k-1)) := by
    field_simp
    ring
  rw [ha, div_le_div_iff₀ (by positivity : 0 < 2*(k-1)) kp]
  linarith only [mul_le_mul_of_nonneg_right hk hC]

/-- Keep the normalization when the rounded ensemble gains mass. -/
theorem normalized {r d b C x : ℝ} (hr : 0 < r) (hd : 0 ≤ d)
    (hv : d ≤ 3/r) (hb : 3/2 ≤ r*b) (hC : 0 ≤ C)
    (hx : (1+d)*x ≤ (3/(2*r)+b*d)*C) :
    x ≤ ((3/2+3*b)*C)/(r+3) := by
  have h0 := (le_div_iff₀ hr).mp hv
  have h1 : 0 ≤ (r*b-3/2)*(3-r*d) :=
    mul_nonneg (by linarith only [hb]) (by linarith only [h0])
  have h2 : (3/(2*r)+b*d)*(r+3) ≤ (1+d)*(3/2+3*b) := by
    apply le_of_mul_le_mul_left _ hr
    have he : r*((3/(2*r)+b*d)*(r+3)) =
        (3/2+r*b*d)*(r+3) := by
      field_simp
      ring
    rw [he]
    linarith only [h1]
  have h3 := mul_le_mul_of_nonneg_right h2 hC
  have hp : 0 < r+3 := by positivity
  rw [le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ (show 0 < 1+d by positivity)
  linarith only [h3, mul_le_mul_of_nonneg_right hx hp.le]

theorem pathMass {E R D m g : ℝ} (hm : 1 ≤ m)
    (hE : 0 ≤ E) (hd : D ≤ 4*(R-E))
    (hg : 1-E-5*m^2*D ≤ g) : 1-20*m^2*R ≤ g := by
  have h : 1 ≤ 20*m^2 := by nlinarith
  linarith only [hg, mul_le_mul_of_nonneg_left hd (sq_nonneg m),
    mul_le_mul_of_nonneg_right h hE]

theorem ceiling {m k : ℝ} (h : (m-1)^2 + 1 ≤ k) : m^2 ≤ 2*k := by
  linarith only [h, sq_nonneg (m-2)]

theorem missing {m k R E g : ℝ} (hk : 0 < k) (hm : m^2 ≤ 2*k)
    (hr : 0 ≤ R) (hE : E ≤ R) (hg : 1-20*m^2*R ≤ g)
    (loss : 3*g ≤ 1024*(4*m)^2*E) :
    1/(11000*k) < R := by
  rw [div_lt_iff₀ (by positivity : 0 < 11000*k)]
  linarith only [loss, hg, mul_le_mul_of_nonneg_left hE (sq_nonneg m),
    mul_le_mul_of_nonneg_right hm hr]

def rowPrice (s : ℝ) : ℝ := 2 + 8*(4*s+8)/(s^2-1)

theorem boundedPrice {s : ℝ} (ha : 5 ≤ s) (hb : s ≤ 6) :
    3*s+3*rowPrice s/2 ≤ 32 := by
  have h : 0 < s^2-1 := by nlinarith
  have h' : 0 ≤ (s-5)*(1+(6-s)*(3*s+4)) :=
    mul_nonneg (by linarith) (add_nonneg (by norm_num)
      (mul_nonneg (by linarith) (by linarith)))
  have hq : 3*s+3*rowPrice s/2 =
      32-(s-5)*(1+(6-s)*(3*s+4))/(s^2-1) := by
    unfold rowPrice
    field_simp
    ring
  rw [hq]
  exact sub_le_self _ (div_nonneg h' h.le)

theorem lowering {r s : ℝ} (hr : 0 < r) (ha : 5 ≤ s) (hb : s ≤ 6) :
    (1+3/r)*(s-32/(r+3)) ≤ s-3*rowPrice s/(2*r) := by
  have hx : (1+3/r)*(s-32/(r+3)) = s+(3*s-32)/r := by
    field_simp
    ring
  have hy : s-3*rowPrice s/(2*r) = s+(-(3*rowPrice s)/2)/r := by
    field_simp
    ring
  rw [hx,hy]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (by
    linarith only [boundedPrice ha hb]) hr.le)

theorem transfer {r s x y d e g : ℝ}
    (hr : 0 < r) (ha : 5 ≤ s) (hb : s ≤ 6) (hs : 5 < s-32/(r+3))
    (hx : s < x) (hg : 0 ≤ g) (hd : 0 ≤ d) (hv : d ≤ 3/r)
    (he : |e| ≤ 3*rowPrice s/(2*r)) (h : (1+d)*y = x+e+g) :
    s-32/(r+3) < y := by
  have hp : 0 < 1+d := by linarith
  apply lt_of_mul_lt_mul_left _ hp.le
  have ht := mul_le_mul_of_nonneg_right (add_le_add (le_refl 1) hv)
    (show 0 ≤ s-32/(r+3) by linarith)
  linarith only [h, hx, hg, (abs_le.mp he).1, ht, lowering hr ha hb]

theorem scale (k s : ℝ) :
    (s+4)/16 - ((s-32/((k-1)+3))+4)/16 = 2/(k+2) := by
  rw [show k-1+3 = k+2 by ring]
  ring

def flatS : ℝ := 32458457/6250000
def flatPrice : ℝ := 64916913112967/12500000000000
def error : ℝ := 83301496704939241234825326157214693 /
    3381629769402830000000000000000000000000000

theorem charges : error < 3/10^8 ∧ flatPrice + 3/10^8/16 < flatS ∧
    (4+flatS)/16 = 57458457/10^8 := by
  norm_num [error, flatPrice, flatS]

theorem upper {ι : Type*} [Fintype ι] (a z : ι → ℝ) {N B q : ℝ}
    (hn : 0 < N)
    (hid : B-flatPrice*N+q = ∑ i, a i*z i)
    (hq : 0 ≤ q) (ha : ∑ i, |a i| ≤ error) (hz : ∀ i, |z i| ≤ N/16) :
    B < flatS*N := by
  have h : ∑ i, a i*z i ≤ (∑ i, |a i|)*(N/16) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum ?_
    intro i _
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)
  have h₁ := mul_le_mul_of_nonneg_right (ha.trans charges.1.le)
    (show 0 ≤ N/16 by positivity)
  linarith only [hid,hq,h,h₁,mul_lt_mul_of_pos_right charges.2.1 hn]

theorem residuals :
    (7:ℝ)/10^8 < 9683939726977581920658634079 / 128998930092358361285808133400781250 ∧
    (4:ℝ)/10^4 < 27524164771184039613587 / 66477285156250008509092500 := by norm_num

theorem comparisons :
    (4 + (32458456:ℝ)/6250000)/16 = 57458456/10^8 ∧
    (4 + (3256:ℝ)/625)/16 = 5756/10^4 ∧
    Cloning.Growth.target/4 < 5756/10^4 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  exact lt_trans Cloning.Growth.decimal.2 (by norm_num)

/-- Unnormalized residual on the two-level table, in the paper's units. -/
def curve (t : ℝ) : ℝ :=
  (-70712805856667740855229649*t+46260769930323053151195250000)*t
    - 7546763716059669420493636800000

theorem interval {t : ℝ} (hl : 315 ≤ t) (hu : t ≤ 340) : 0 < curve t := by
  have hp : 0 ≤ (t-315)*(340-t) :=
    mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  unfold curve
  linarith only [hp, hu]

theorem mesh {k L : ℝ} (hk : 1157 ≤ k) (hL : 0 ≤ L) (he : L^2 = k-1) :
    5/(2*L) ≤ 5/68 := by
  have h : 34 ≤ L := by nlinarith
  rw [div_le_div_iff₀ (by linarith : 0 < 2*L) (by norm_num : (0:ℝ) < 68)]
  linarith

end
end Cloning.Levels

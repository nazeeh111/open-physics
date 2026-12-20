import Cloning.PrivateLabel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Block-diagonal prices

The finite partition bound, the two-coordinate Rayleigh comparison, and
the scalar estimates for the correction and the missing matrix entry.
The semidefinite duality and geometric reductions are in the paper.
-/

namespace Cloning.Pinching
noncomputable section
open scoped RealInnerProductSpace
open Cloning.PrivateLabel

section
variable {I H K : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]

theorem label_bound (P : Partition I H) (W : H →ₗ[ℝ] K)
    (h : ∀ i x, ‖W (P.op i x)‖ = ‖P.op i x‖) (u : H) :
    ‖W u‖^2 ≤ (Fintype.card I : ℝ) * ‖u‖^2 := by
  have ha : ‖W u‖ ≤ ∑ i, ‖W (P.op i u)‖ := by
    have e : W u = ∑ i, W (P.op i u) := by
      rw [← map_sum, P.total]
    rw [e]
    exact norm_sum_le _ _
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : I => (1:ℝ)) (fun i => ‖W (P.op i u)‖)
  have he : ∑ i, ‖P.op i u‖^2 = ‖u‖^2 := by
    simpa only [real_inner_self_eq_norm_sq] using project_inner P u u
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at cs
  have hh := (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans cs
  simp_rw [h, he] at hh
  exact hh

theorem overlap (W : H →ₗ[ℝ] K) (u v : H) (p : ℝ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ha : ‖W u‖ = 1) (hb : ‖W v‖ = 1)
    (hbnd : ‖W (u-v)‖^2 ≤ p*‖u-v‖^2) :
    1 - p * (1-⟪u,v⟫) ≤ ⟪W u,W v⟫ := by
  rw [map_sub, norm_sub_sq_real, norm_sub_sq_real, hu,hv,ha,hb] at hbnd
  linarith

end

theorem square_cut {x y : ℝ} (hy : 0 ≤ y) (h : x^2 ≤ y^2) : x ≤ y := by
  by_contra! hf
  nlinarith [mul_pos (sub_pos.mpr hf) (show 0 < x+y by linarith)]

/-- A two by two Rayleigh estimate with a prescribed spectral radius. -/
theorem rayleigh {x y r u o : ℝ} (hr : 0 ≤ r) (h : u^2+o^2 ≤ r^2) :
    u*(x^2-y^2)+2*o*x*y ≤ r*(x^2+y^2) := by
  apply square_cut (by positivity)
  have ha := mul_le_mul_of_nonneg_right h (sq_nonneg (x^2+y^2))
  linear_combination ha + sq_nonneg (o*(x^2-y^2)-2*u*x*y)

def edge (c l M J : ℝ) := c^2+l*c*(M+J)/2

theorem edge_bound {c l M J : ℝ} (hc : 1/2 ≤ c)
    (hl : 0 ≤ l) (hm : 1/2 ≤ M) (hj : M ≤ J) :
    (1+l)/4 ≤ edge c l M J := by
  have h1 : 1/4 ≤ c^2 := by nlinarith
  have h2 : 1/2 ≤ c*(M+J) := by
    nlinarith [mul_le_mul hc (show 1 ≤ M+J by linarith)
      (by norm_num) (show 0 ≤ c by linarith)]
  unfold edge
  linarith [mul_le_mul_of_nonneg_left h2 hl]

theorem radial_bound {c l M J : ℝ} (hc : 1/2 ≤ c)
    (hl : 0 ≤ l) (hu : l ≤ 1) (hm : 1/2 ≤ M) (hj : M ≤ J) (hv : J ≤ 1) :
    l*(1+J)*(1-M^2) ≤ 4*(M+c)*edge c l M J := by
  have ho := edge_bound hc hl hm hj
  have h1 : l*(1+J) ≤ 2*l := by nlinarith
  have h2 : 0 ≤ l*(1+J) :=
    mul_nonneg hl (by linarith)
  have h3 := mul_le_mul_of_nonneg_right (show 1 ≤ M+c by linarith)
    (show 0 ≤ edge c l M J by linarith)
  linarith [mul_nonneg h2 (sq_nonneg M)]

/-- M is the cosine of the sum of the two projection angles, J the
cosine of the difference. The two diagonal entries are m0 ± u. -/
theorem angular {x y c l M J u : ℝ} (hc : 1/2 ≤ c) (hl : 0 ≤ l)
    (hu : l ≤ 1) (hm : 1/2 ≤ M) (hj : M ≤ J) (hv : J ≤ 1)
    (hd : u^2 = l^2*(1-M^2)*(1-J^2)/4) :
    (l*(1+M*J)/2+u)*x^2 + (l*(1+M*J)/2-u)*y^2 + 2*edge c l M J*x*y ≤
      (c^2+l*(1+c)*(1+M)/2)*(x^2+y^2) := by
  have ho : 0 ≤ edge c l M J := by linarith [edge_bound hc hl hm hj]
  have ha := radial_bound hc hl hu hm hj hv
  have hh := mul_le_mul_of_nonneg_left ha
    (show 0 ≤ l*(1-J)/4 by exact div_nonneg (mul_nonneg hl (sub_nonneg.mpr hv)) (by norm_num))
  let d := l*(1-J)*(M+c)/2
  have h0 : 0 ≤ d := div_nonneg
    (mul_nonneg (mul_nonneg hl (sub_nonneg.mpr hv)) (by linarith)) (by norm_num)
  have hb : u^2+(edge c l M J)^2 ≤ (edge c l M J+d)^2 := by
    rw [hd]
    dsimp [d]
    linear_combination hh + sq_nonneg (l*(1-J)*(M+c)/2)
  have h := rayleigh (x:=x) (y:=y) (add_nonneg ho h0) hb
  dsimp [d,edge] at h
  unfold edge
  linear_combination h

theorem extreme (c l M x : ℝ) :
    2*(l*(1+M)/2+edge c l M 1)*x^2 =
      (c^2+l*(1+c)*(1+M)/2)*(x^2+x^2) := by
  unfold edge
  ring

/-- Slope identity at a stationary point of the scalar comparison. -/
theorem stationary {p z c l a : ℝ}
    (h : (2*c+l*a)*8*z = p*l*(1+c)*(1+z)*(1-3*z)) :
    (2*c+l*a)^2*192*z^2 = 3*p^2*l^2*(1+c)^2*(1+z)^2*(1-3*z)^2 := by
  have g : ((2*c+l*a)*8*z)^2 = (p*l*(1+c)*(1+z)*(1-3*z))^2 := congrArg (· ^ 2) h
  linear_combination 3*g

theorem slope {z l c a : ℝ} (hz : 0 ≤ z) (ht : z ≤ 9/50)
    (hl : 952/1000 ≤ l) (hu : l ≤ 954/1000) (hc : 9/10 ≤ c)
    (ha : 0 ≤ a) (hb : a ≤ 952/1000) :
    3/100 < 3*l^2*(1+c)^2*(1+z)^2*(1-3*z)^2/(32*(2*c+l*a)*(1+3*z^2)) := by
  have h1 : 0 ≤ l := by linarith
  have h2 : 0 < 2*c+l*a := by linarith [mul_nonneg h1 ha]
  have h3 : 133/100*(2*c+l*a) ≤ (1+c)^2 := by
    have h4 := mul_le_mul hu hb ha (by norm_num : (0:ℝ) ≤ 954/1000)
    nlinarith [sq_nonneg (c-9/10)]
  have hz' : (1+9/50 : ℝ)*(1-3*(9/50)) ≤ (1+z)*(1-3*z) := by
    nlinarith [mul_le_mul ht ht hz (by norm_num)]
  have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 952/1000) hl 2
  have h5 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (1+9/50)*(1-3*(9/50))) hz' 2
  have h6 : 1+3*z^2 ≤ 1+3*(9/50:ℝ)^2 := by
    nlinarith [mul_le_mul ht ht hz (by norm_num)]
  have w := mul_le_mul (mul_le_mul h4 h5 (by positivity) (by positivity)) h3
    (by positivity) (by positivity)
  rw [lt_div_iff₀ (by positivity)]
  rw [mul_pow] at w
  linarith only [w, mul_le_mul_of_nonneg_left h6 h2.le, h2]

theorem last_slope {p k fp fk s q : ℝ} (hp : 1 < p) (hp' : p < k)
    (hq : q < 6/100) (he : 2*fk-s = q*(k-1)) (hf : 3/100*(k-p) < fk-fp) :
    (2*fp-s)/(p-1) < q := by
  apply (div_lt_iff₀ (by linarith : 0 < p-1)).mpr
  nlinarith [mul_lt_mul_of_pos_right hq (sub_pos.mpr hp')]

theorem norm_cost (a b h : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : h^2 ≤ a*b) : 2*|h| ≤ a+b := by
  apply square_cut (by linarith)
  rw [mul_pow,sq_abs]
  nlinarith [sq_nonneg (a-b)]

theorem pair_map (x y z b : ℝ) (hl : 0 ≤ b) (hu : b ≤ 1) :
    0 ≤ x^2+y^2+z^2+2*b*x*y ∧
    x^2+y^2+z^2+2*b*x*y ≤ (1+b)*(x^2+y^2+z^2) := by
  constructor
  · nlinarith only [sq_nonneg z, mul_nonneg hl (sq_nonneg (x+y)),
      mul_nonneg (sub_nonneg.mpr hu) (add_nonneg (sq_nonneg x) (sq_nonneg y))]
  · nlinarith only [mul_nonneg hl (sq_nonneg (x-y)), mul_nonneg hl (sq_nonneg z)]

theorem pair_geometry :
    1-2*(1-64/67:ℝ) = 61/67 ∧ 1-(61/67:ℝ)^2=3*(16/67)^2 ∧
      (1+(61/67+3*16/67)/2)/2 = (243/268:ℝ) := by norm_num

def gap (s : ℝ) := 8/(s-1)*(1+64/67)*243/268-s+2*(64/67)^2

theorem forced {s h budget : ℝ} (hg : budget ≤ 2*s-4*(64/67)^2)
    (ht : 2*(8/(s-1)*(1+64/67)*243/268) ≤ budget+2*h) :
    gap s ≤ h := by unfold gap; linarith

theorem decreasing {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) : gap y ≤ gap x := by
  have h : (8:ℝ)/(y-1) ≤ 8/(x-1) :=
    div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr hx) (sub_le_sub_right hxy 1)
  unfold gap
  linarith only [h,hxy]

def domA : ℝ := 131/134
def domB : ℝ := 3/134
def ca : ℝ := 27*domA^2/8
def cb : ℝ := 9*domA*domB

theorem primal_ratios :
    3*domA^2/ca+domA*domB/cb = 1 ∧
      domA*domB/ca+3*domB^2/cb = 17/1179 ∧ (17:ℝ)/1179 < 1 := by
  norm_num [ca,cb,domA,domB]

theorem primal_entry (s : ℝ) :
    let d := 8/(s-1)
    let r := 2*s-4*(64/67)^2-d*ca-d*cb
    (d*cb-d*ca*domB/domA-r)/2 = gap s := by
  dsimp [gap,ca,cb,domA,domB]
  ring

theorem primal_remainder {s : ℝ} (hs : 5197/1000 ≤ s) :
    11/50 < 2*s-4*(64/67)^2-8/(s-1)*ca-8/(s-1)*cb := by
  have he : 8/(s-1) ≤ (8:ℝ)/(5197/1000-1) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (sub_le_sub_right hs 1)
  unfold ca cb domA domB
  linarith only [he,hs]

theorem trial_lower {R G G₀ L p : ℝ} (hp : 1 < p)
    (h : G₀ ≤ G+(p-1)*R) (hb : G ≤ L) :
    (G₀-L)/(p-1) ≤ R :=
  (div_le_iff₀ (sub_pos.mpr hp)).mpr (by linarith)

theorem rank_shift (p k c : ℝ) (hk : 1 < k) :
    let a := k*(1-c)/2
    let delta := (p-1)/(k-1)
    1 - 2*a/k*(1+delta*(k-1)) = 1-p*(1-c) := by
  have hg : k-1 ≠ 0 := ne_of_gt (sub_pos.mpr hk)
  have hk' : k ≠ 0 := by linarith
  dsimp
  field_simp
  ring

/-- Both Schur ratios for the explicitly matched rank-one vectors. -/
theorem matching {d a b z : ℝ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (hz : 0 < z) (hu : z ≤ 1/3) (h : b < a) :
    let x := 3*d*a^2*(1+z)
    let y := d*a*b*(1+z)/z
    d*(3*a^2/x+a*b/y) = 1 ∧
    d*(a*b/x+3*b^2/y) = b*(3*z+1/3)/(a*(1+z)) ∧
    d*(a*b/x+3*b^2/y) < 1 := by
  have hp : 0 < 1+z := by linarith
  let x := 3*d*a^2*(1+z)
  let y := d*a*b*(1+z)/z
  have h1 : d*(3*a^2/x+a*b/y) = 1 := by
    dsimp [x,y]
    field_simp
    ring
  have h2 : d*(a*b/x+3*b^2/y) = b*(3*z+1/3)/(a*(1+z)) := by
    dsimp [x,y]
    field_simp
    ring
  refine ⟨h1,h2,?_⟩
  change d*(a*b/x+3*b^2/y) < 1
  rw [h2, div_lt_iff₀ (by positivity), one_mul]
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (by linarith : 3*z+1/3 ≤ 1+z) hb.le)
    (mul_lt_mul_of_pos_right h hp)

theorem budget_fill {a b k A B L M : ℝ} (ha : 0 < a) (hk : 1 < k) (hsum : a+b=1)
    (hm : (k-1)*M = k*B+(1-k*b)*A/a-L)
    (hs : M < B-b*A/a) :
    0 < L-A-B ∧
    (k-1)*b*A/a+(L-A-B) = (k-1)*(B-M) := by
  have hh : L-A-B = (k-1)*(B-b*A/a-M) := by
    field_simp at hm ⊢
    linear_combination hm - A*hsum
  refine ⟨?_,?_⟩
  · rw [hh]
    exact mul_pos (sub_pos.mpr hk) (sub_pos.mpr hs)
  · rw [hh]
    ring

theorem matched_trace {z d k a b : ℝ} (hz : 0 < z) (ha : 0 < a)
    (h : k*b*(1+3*z^2) = 3*z^2) :
    k*(d*a*b*(1+z)/z)+(1-k*b)*(3*d*a^2*(1+z))/a =
      3*d*a*(1+z)^2/(1+3*z^2) := by
  have hp : 0 < 1+3*z^2 := by positivity
  rw [show (1-k*b)*(3*d*a^2*(1+z))/a =
    (1-k*b)*(3*d*a*(1+z)) from by field_simp; ring]
  field_simp
  linear_combination d*a*(1+z)*(1-3*z)*h

theorem objective_match {b d a z : ℝ} (ha : 0 < a) (hz : 0 < z) :
    d*a*b*(1+z)/z-b*(3*d*a^2*(1+z))/a =
    d*a*b*(1+z)*(1-3*z)/z := by
  field_simp
  ring

theorem cubic_increases {x y : ℝ} (hx : 5 ≤ x) (hy : 5 ≤ y) (h : x ≤ y) :
    Cloning.poly x ≤ Cloning.poly y := by
  have hp : 0 ≤ x^2+x*y+y^2-2*(x+y)-17 := by
    nlinarith [mul_le_mul hx hy (by norm_num) (by linarith)]
  unfold Cloning.poly
  linarith only [mul_nonneg (sub_nonneg.mpr h) hp]

theorem entry {s : ℝ} (hs : Cloning.Root s) :
    70682410/10^10 < gap s ∧ gap s < 70682411/10^10 := by
  let a : ℝ := 5197042499290087/10^15
  let b : ℝ := 5197042499290088/10^15
  have h0 : 5 ≤ s := by linarith [hs.lo]
  have ha : a ≤ s := by
    by_contra! h
    have h1 := cubic_increases h0 (show 5 ≤ a by norm_num [a]) h.le
    have h2 : Cloning.poly a < 0 := by norm_num [Cloning.poly,a]
    linarith [hs.zero]
  have hb : s ≤ b := by
    by_contra! h
    have h1 := cubic_increases (show 5 ≤ b by norm_num [b]) h0 h.le
    have h2 : 0 < Cloning.poly b := by norm_num [Cloning.poly,b]
    linarith [hs.zero]
  constructor
  · exact lt_of_lt_of_le (by norm_num [gap,b]) (decreasing (by linarith) hb)
  · exact lt_of_le_of_lt (decreasing (by norm_num [a]) ha) (by norm_num [gap,a])

end
end Cloning.Pinching

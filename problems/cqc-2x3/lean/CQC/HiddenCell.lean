import CQC.HiddenGrid

/-! Certified lower bounds for a rectangle. The rectangle has
closed edges, but the point passed to the Hessian test belongs
to the open disk and is off the horizontal axis. -/

noncomputable section
namespace CQC.Hidden

structure Rect where
  l : ℝ
  r : ℝ
  m : ℝ
  n : ℝ

namespace Rect

variable (W : Rect)

def s := rad2 W.l W.m
def t := rad2 W.r W.n
def d := dL W.s
def e := eL W.s
def D1 := dU W.t
def E1 := eU W.t
def xl := xx W.r W.d W.E1
def xu := xx W.l W.D1 W.e
def yl := yy W.r W.d W.e
def lowD := W.d-cb*(1-W.l)*dU W.n
def lowY := W.yl-cb*(1-W.l)*eU W.n
def line (b : ℝ) := (1-b)*W.lowD+2*b*W.lowY
def S := min (W.line W.m) (W.line W.n)
def j := 4*(1-W.l)*max ((W.xl-cb*dU W.n)^2) ((W.xu-ca*dL W.m)^2)
def R := mFloor W.l W.m-4*W.r*W.xu
def center (s : ℝ) := fL s-cb-4*s*xx s (dU s) (eL s)
def near := max 0 (max (if 3/8 ≤ W.d then center W.s else 0)
  (if W.D1 ≤ 3/8 then center W.t else 0))
def slope := 4*(1-W.r)*W.d*W.d^2 / (av W.t W.D1 W.E1 * av W.r W.D1 W.E1)
  - cb*(fU W.n-1)/W.n

def good : Prop := 0 < W.S ∧ (W.n*W.j < W.R*W.S ∨
  (W.n < 1 ∧ 0 ≤ W.near*W.S +
    min (W.m*(W.slope*W.S-W.j)) (W.n*(W.slope*W.S-W.j))))

end Rect

structure InBox (W : Rect) (p b : ℝ) : Prop where
  l0 : 0 ≤ W.l
  lp : W.l ≤ p
  pr : p ≤ W.r
  r1 : W.r ≤ 1
  p1 : p < 1
  m0 : 0 ≤ W.m
  mb : W.m ≤ b
  bn : b ≤ W.n
  n1 : W.n ≤ 1
  b0 : 0 < b
  b1 : b < 1

theorem line_endpoint {u v a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    min (u+a*v) (u+b*v) ≤ u+x*v := by
  rcases le_total 0 v with h|h
  · exact min_le_of_left_le (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha h))
  · exact min_le_of_right_le (add_le_add le_rfl (mul_le_mul_of_nonpos_right hb h))

namespace InBox
variable {W : Rect} {p b : ℝ} (H : InBox W p b)
include H

theorem s0 : 0 ≤ W.s := H.m0.trans (rad2_ge H.l0 (H.mb.trans H.b1.le))
theorem sL : W.s ≤ rad2 p b := rad2_mono H.lp H.p1.le H.mb H.b1.le
theorem tU : rad2 p b ≤ W.t := rad2_mono H.pr H.r1 H.bn H.n1
theorem t1 : W.t ≤ 1 := rad2_le H.r1 H.n1
theorem sP : 0 < rad2 p b := H.b0.trans_le (rad2_ge (H.l0.trans H.lp) H.b1.le)
theorem sH : rad2 p b < 1 := rad2_lt H.p1 H.b1
theorem s1 : W.s < 1 := H.sL.trans_lt H.sH
theorem d0 : 0 < W.d := dL_pos H.s1.le
theorem e0 : 0 < W.e := eL_pos H.s1.le
theorem d1 : W.d ≤ D (rad2 p b) ∧ D (rad2 p b) ≤ W.D1 :=
  d_interval H.s0 H.sL H.tU H.t1 H.sP H.sH
theorem e1 : W.e ≤ E (rad2 p b) ∧ E (rad2 p b) ≤ W.E1 :=
  e_interval H.s0 H.sL H.tU H.t1 H.sP H.sH
theorem d2 : D (rad2 p b) ≤ 2*W.e := by
  have hu : W.D1 ≤ 1/2 := d_ceil H.t1
  have hl : 2/5 ≤ W.e := e_floor H.s0 H.s1.le
  linarith only [hu,hl,H.d1.2]
theorem du2 : W.D1 ≤ 2*W.e := by
  have hu : W.D1 ≤ 1/2 := d_ceil H.t1
  have hl : 2/5 ≤ W.e := e_floor H.s0 H.s1.le
  linarith only [hu,hl]

theorem dB : dL W.m ≤ D b ∧ D b ≤ dU W.n :=
  d_interval H.m0 H.mb H.bn H.n1 H.b0 H.b1
theorem eB : eL W.m ≤ E b ∧ E b ≤ eU W.n :=
  e_interval H.m0 H.mb H.bn H.n1 H.b0 H.b1

theorem Xl : W.xl ≤ xx p (D (rad2 p b)) (E (rad2 p b)) :=
  xx_mono (H.l0.trans H.lp) H.pr H.r1 H.d0 H.d1.1 (H.e0.trans_le H.e1.1) H.e1.2
    (H.d2.trans (by linarith only [H.e1.1]))

theorem Xu : xx p (D (rad2 p b)) (E (rad2 p b)) ≤ W.xu :=
  xx_mono H.l0 H.lp H.p1.le (H.d0.trans_le H.d1.1) H.d1.2 H.e0 H.e1.1 H.du2

theorem Yl : W.yl ≤ yy p (D (rad2 p b)) (E (rad2 p b)) :=
  yy_mono (H.l0.trans H.lp) H.pr H.r1 H.d0 H.d1.1 H.e0 H.e1.1
    (H.d2.trans (by linarith only [H.e1.1]))

theorem s_bound {c : ℝ} (hc : ca ≤ c) (hc' : c ≤ cb) :
    W.S ≤ remS c p b (rad2 p b) := by
  have hp := sub_pos.mpr H.p1
  have hd := (strip H.b0 H.b1).1
  have he := (eL_pos (H.mb.trans H.b1.le)).trans_le H.eB.1
  have h₂ := ca_pos.trans_le hc
  have ha : c*(1-p) ≤ cb*(1-W.l) := mul_le_mul hc' (sub_le_sub le_rfl H.lp) hp.le
    (h₂.le.trans hc')
  have hm : W.lowD ≤ D (rad2 p b) - c*(1-p)*D b := sub_le_sub H.d1.1
    (mul_le_mul ha H.dB.2 hd.le ((mul_pos h₂ hp).le.trans ha))
  have hn : W.lowY ≤ yy p (D (rad2 p b)) (E (rad2 p b)) - c*(1-p)*E b :=
    sub_le_sub H.Yl (mul_le_mul ha H.eB.2 he.le ((mul_pos h₂ hp).le.trans ha))
  have hq : W.S ≤ W.line b := by
    unfold Rect.S Rect.line
    have h := line_endpoint (u := W.lowD) (v := 2*W.lowY-W.lowD) H.mb H.bn
    have hi (t : ℝ) : (1-t)*W.lowD+2*t*W.lowY = W.lowD+t*(2*W.lowY-W.lowD) := by ring
    simpa only [hi] using h
  exact hq.trans (add_le_add (mul_le_mul_of_nonneg_left hm (sub_pos.mpr H.b1).le)
    (mul_le_mul_of_nonneg_left hn (by linarith only [H.b0])))

theorem j_bound {c : ℝ} (hc : ca ≤ c) (hc' : c ≤ cb) :
    4*b*(1-p)*(xx p (D (rad2 p b)) (E (rad2 p b))-c*D b)^2 ≤ b*W.j := by
  have hl := dL_pos (H.mb.trans H.b1.le)
  have hm := (strip H.b0 H.b1).1
  have hq := ca_pos.trans_le hc
  have ha := sub_le_sub H.Xl (mul_le_mul hc' H.dB.2 hm.le (hq.le.trans hc'))
  have hb := sub_le_sub H.Xu (mul_le_mul hc H.dB.1 hl.le hq.le)
  unfold Rect.j
  rw [show 4*b*(1-p) = b*(4*(1-p)) by ring,mul_assoc b]
  apply mul_le_mul_of_nonneg_left _ H.b0.le
  refine mul_le_mul (by linarith only [H.lp] : 4*(1-p) ≤ 4*(1-W.l))
    ?_ (sq_nonneg _) (by linarith only [H.lp,H.p1])
  rcases le_total 0 (xx p (D (rad2 p b)) (E (rad2 p b))-c*D b) with he|he
  · exact le_max_of_le_right (pow_le_pow_left₀ he hb _)
  · exact le_max_of_le_left (by nlinarith only [ha,he])

theorem r_bound {c : ℝ} (hc' : c ≤ cb) : W.R ≤ remR c p b (rad2 p b) := by
  have h₁ := H.l0.trans H.lp
  have h₂ := H.d0.trans_le H.d1.1
  have h₃ := H.e0.trans_le H.e1.1
  exact sub_le_sub (floor_lower H.l0 H.lp H.p1 H.m0 H.mb H.b1 hc')
    (mul_le_mul (by linarith only [H.pr]) H.Xu
      (div_nonneg (sq_nonneg _) (av_pos h₁ H.p1.le h₂ h₃).le)
      (by linarith only [H.pr,h₁]))

end InBox
end CQC.Hidden

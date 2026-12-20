import CQC.SeparatedPolynomial
import Mathlib.Tactic.LinearCombination

/-! The determinant reduction with both weight choices. Here t
is the inner product of the two unit vectors (c in the paper). -/
noncomputable section
namespace CQC.Separated

def well (x : Coeff) : Prop :=
  0 < x.m ∧ x.m ≤ 8*x.q ∧ x.q ≤ x.p ∧ x.m ≤ x.p+x.q

theorem theta_pos (w : ℝ) : 0 < theta w := by
  unfold theta floorVal
  positivity

theorem bounds_shift {w : ℝ} (hl : 2/5 ≤ w) (hh : w ≤ 1) :
    59/1000 < shift w ∧ shift w < 677/1000 := by
  have wn : 0 ≤ w := by linarith
  have low (n : ℕ) := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2/5) hl n
  have up (n : ℕ) := pow_le_pow_left₀ wn hh n
  unfold shift theta floorVal
  constructor
  · linarith only [low 2,low 4,low 6]
  · linarith only [up 2,up 4,up 6]

theorem bounds_num {w e f : ℝ} (wl : 2/5 ≤ w) (wh : w ≤ 1)
    (el : 0 ≤ e) (eh : e ≤ cap) (fl : 0 ≤ f) (fh : f ≤ cap) :
    62/100 < main e ∧ 62/100 < main f ∧
    724/1000 < rem e f ∧ 0 < lnum w e f ∧
    lnum w e f ≤ 171/100 * main e ∧
    615/1000 * main f ≤ jnum w e f := by
  obtain ⟨dl,dh⟩ := bounds_shift wl wh
  unfold cap at eh fh
  unfold lnum jnum rem main credit floorVal k
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem coeff_well {w e f t : ℝ} (wl : 2/5 ≤ w) (wh : w ≤ 1)
    (el : 0 ≤ e) (eh : e ≤ cap) (fl : 0 ≤ f) (fh : f ≤ cap)
    (tl : 0 ≤ t) (th : t ≤ 1) : well (coeffs w e f t) := by
  obtain ⟨he,hf,_,hl,hu,hj⟩ := bounds_num wl wh el eh fl fh
  have pa : 0 < main e := by linarith
  have pb : 0 < main f := by linarith
  have pm := mul_pos pa pb
  have a : 615/1000*(main e*main f) ≤ paired w e f := by
    unfold paired
    linarith only [mul_le_mul_of_nonneg_right hj pa.le]
  have b : 0 ≤ other w e f := by unfold other k; positivity
  have b' : other w e f ≤ 107/500*(171/100)*(main e*main f) := by
    unfold other k
    linarith only [mul_le_mul_of_nonneg_right hu pb.le]
  have c : 0 ≤ mix t e f := by unfold mix k; positivity
  have c' : mix t e f ≤ 107/500*(main e*main f) := by
    unfold mix k
    linarith only [mul_le_mul_of_nonneg_right th pm.le]
  simp only [well,coeffs,mid,divi]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a,b,b',c,c',pm]

theorem blend_y {x y : Coeff} (hx : well x) (hy : well y)
    {z i : ℝ} (zl : 0 ≤ z) (zh : z ≤ 1/8) (il : 0 ≤ i) (ih : i ≤ 2) :
    0 ≤ (blend x y z i).q ∧
    -(x.m*y.m)/4 ≤ (blend x y z i).p-(blend x y z i).q ∧
    7/4*(x.m*y.m) ≤ (blend x y z i).p+(blend x y z i).q ∧
    (z = 0 ∨ i = 0 → (blend x y z i).q ≤ (blend x y z i).p) := by
  obtain ⟨xp,xl,xq,xs⟩ := hx
  obtain ⟨yp,yl,yq,ys⟩ := hy
  have X := mul_nonneg (show 0 ≤ 1-z by linarith) yp.le
  have Y := mul_nonneg (show 0 ≤ 1+z by linarith) xp.le
  have V := mul_pos xp yp
  have H := mul_le_mul_of_nonneg_right zh V.le
  have A := mul_nonneg (mul_nonneg zl il) V.le
  have B := mul_nonneg (mul_nonneg zl (sub_nonneg.mpr ih)) V.le
  have L := mul_le_mul_of_nonneg_right xq X
  have R := mul_le_mul_of_nonneg_right yq Y
  simp only [blend]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right xl X, mul_le_mul_of_nonneg_right yl Y,H,A]
  · linarith only [L,R,B,H]
  · linarith only [mul_le_mul_of_nonneg_right xs X,mul_le_mul_of_nonneg_right ys Y,H]
  · rintro (rfl|rfl)
    · linarith only [L,R]
    · linarith only [L,R,mul_nonneg zl V.le]

theorem slope {x y : Coeff} (hx : well x) (hy : well y)
    {z i t : ℝ} (zl : 0 ≤ z) (zh : z ≤ 1/8) (il : 0 ≤ i) (ih : i ≤ 2)
    (tl : 0 ≤ t) (h : z=0 ∨ i=0 ∨ 1/5 ≤ t) :
    0 ≤ (blend x y z i).p*(1+t)-(blend x y z i).q*(1-t) := by
  obtain ⟨_,d,m,s⟩ := blend_y hx hy zl zh il ih
  have hxy := mul_pos hx.1 hy.1
  have ha := mul_le_mul_of_nonneg_right m tl
  rcases h with hz|hi|ht
  · linarith only [s (.inl hz),ha,mul_nonneg hxy.le tl]
  · linarith only [s (.inr hi),ha,mul_nonneg hxy.le tl]
  · linarith only [d,ha,hxy,mul_le_mul_of_nonneg_left ht hxy.le]

theorem ray_bound {a : Coeff} {w t p q r n : ℝ} (ha : 0 ≤ a.q)
    (th : t ≤ 1) (hp : p=(1+t)*r) (hq : q ≤ (1-t)*(1-r))
    (hs : 0 ≤ (n-w^2*(3-t)*r)*(a.p*(1+t)-a.q*(1-t)))
    (hb : 0 ≤ score a w t n) :
    0 ≤ a.s-shift w*(a.p*p+a.q*q) := by
  have wd : 0 ≤ shift w := mul_nonneg (sq_nonneg _) (theta_pos w).le
  have hδ := mul_nonneg (theta_pos w).le hs
  have ht := mul_le_mul_of_nonneg_left hq (mul_nonneg wd ha)
  have h₁ : 0 ≤ (3-t)*(a.s-shift w*(a.p*((1+t)*r)+a.q*((1-t)*(1-r)))) := by
    unfold score at hb
    unfold shift
    linarith only [hb,hδ]
  rw [hp]
  have h₂ := nonneg_of_mul_nonneg_right h₁ (show 0 < 3-t by linarith)
  linarith only [h₂,ht]

def detNum (x : Coeff) (w a b : ℝ) :=
  x.s - shift w * ((x.p+x.q+x.m)/2*a^2+
     (x.p+x.q-x.m)/2*b^2+(x.p-x.q)*a*b)

theorem det_id (w e f t a b : ℝ) :
    detNum (coeffs w e f t) w a b =
    price w e f t - shift w*(paired w e f*a^2 +
      other w e f*b^2+2*mix t e f*a*b) := by
  simp only [detNum,coeffs,mid,divi]
  ring

theorem choose {x y : Coeff} (hx : well x) (hy : well y)
    {w a b z i : ℝ} (zl : 0 ≤ z) (zh : z ≤ 1/8)
    (h : i*((a+b)^2/2)+(2-i)*((a-b)^2/2) ≤ a^2-b^2)
    (h₁ : 0 ≤ (blend x y z i).s -
      shift w * ((blend x y z i).p*((a+b)^2/2)+(blend x y z i).q*((a-b)^2/2))) :
    0 ≤ detNum x w a b ∨ 0 ≤ detNum y w b a := by
  have hd : 0 ≤ shift w := mul_nonneg (sq_nonneg _) (theta_pos w).le
  have hs := mul_le_mul_of_nonneg_left h (mul_nonneg (mul_nonneg hd zl)
      (mul_pos hx.1 hy.1).le)
  by_contra! hneg
  have A := mul_neg_of_pos_of_neg (mul_pos (show 0 < 1-z by linarith) hy.1) hneg.1
  have B := mul_neg_of_pos_of_neg (mul_pos (show 0 < 1+z by linarith) hx.1) hneg.2
  simp only [detNum] at A B
  simp only [blend] at h₁
  linarith only [h₁,hs,A,B]

/-- A feasible parameter for the sum and difference of unit vectors. -/
theorem geometry {w e f t a b : ℝ}
    (tl : 0 ≤ t) (_th : t ≤ 1)
    (h : a^2+b^2-2*t*a*b ≤ 1-t^2)
    (hcap : w^2*((a+b)^2/2-2*((a-b)^2/2)) ≤
      (1-3*t)*(1-w^2)+2*(1+w)*(e+f)/(1-cap)) :
    ∃ r : ℝ, 0 ≤ r ∧ (a+b)^2/2 = (1+t)*r ∧
      (a-b)^2/2 ≤ (1-t)*(1-r) ∧ w^2*(3-t)*r ≤ capNum w e f t := by
  obtain ⟨r,hp⟩ : ∃ r : ℝ, (a+b)^2/2 = (1+t)*r := by
    exact ⟨_, (mul_div_cancel₀ ((a+b)^2/2) (show 1+t ≠ 0 by linarith)).symm⟩
  have rr := nonneg_of_mul_nonneg_right (hp ▸ (by positivity : 0 ≤ (a+b)^2/2))
      (show 0 < 1+t by linarith)
  have hq : (a-b)^2/2 ≤ (1-t)*(1-r) := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+t by linarith)
    linarith only [h,congrArg (fun y => (1-t)*y) hp]
  refine ⟨r,rr,hp,hq,?_⟩
  unfold capNum
  linarith only [hcap,congrArg (fun y => w^2*y) hp,
    mul_le_mul_of_nonneg_left hq (sq_nonneg w)]

theorem selector {a b : ℝ} (hab : b^2 ≤ a^2) :
    ∃ i : ℝ, (i=0 ∨ i=2) ∧ i*((a+b)^2/2)+(2-i)*((a-b)^2/2) ≤ a^2-b^2 := by
  have h : 0 ≤ (a*b)^2-(b*b)^2 := by
    linarith only [mul_le_mul_of_nonneg_right hab (sq_nonneg b)]
  rcases le_total 0 (a*b) with hn|hn
  · refine ⟨0,Or.inl rfl,?_⟩
    have m : b*b ≤ a*b := by
      by_contra! v
      linarith only [h,mul_pos (show 0<b*b+a*b by linarith) (sub_pos.mpr v)]
    linarith only [m]
  · refine ⟨2,Or.inr rfl,?_⟩
    have m : b*b ≤ -(a*b) := by
      by_contra! v
      linarith only [h,mul_pos (show 0<b*b-a*b by linarith) (sub_pos.mpr v)]
    linarith only [m]

end CQC.Separated

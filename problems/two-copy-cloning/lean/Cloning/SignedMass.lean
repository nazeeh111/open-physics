import Cloning.Joint

/-!
# A bound on the endpoint mass from two individual tests

The proof uses two ordinary squared norms. The individual projections
need not commute. Both proofs assume five contractions on
the endpoint vector. The sharper estimate also uses two single-test
contractions on the mixed vectors. Their derivation from Bell systems
is separate.
-/

namespace Cloning.SignedMass
noncomputable section
open scoped RealInnerProductSpace

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The difference between the two sides is
one half of the square of x-y plus (L-1) times the mean
of the squares of x-dv and y-dw. -/
theorem squares (x y v w : E) (L d : ℝ) (hL : 1 ≤ L) :
    ⟪x,y⟫ + (L-1)*d*(⟪x,v⟫+⟪y,w⟫) ≤
      L*((‖x‖^2+‖y‖^2)/2) + (L-1)*d^2*((‖v‖^2+‖w‖^2)/2) := by
  have h := mul_nonneg (sub_nonneg.mpr hL)
    (add_nonneg (sq_nonneg ‖x-d • v‖) (sq_nonneg ‖y-d • w‖))
  have a := sq_nonneg ‖x-y‖
  simp only [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs] at h a
  linarith only [h,a]

theorem translated {P Q : E →ₗ[ℝ] E} (hp : Joint.Projection P) (hq : Joint.Projection Q)
    (x y f g : E) {a : ℝ}
    (hx : P x = x) (hy : Q y = y) (hf : P f = f) (hg : Q g = g)
    (nf : ‖f‖^2 = a) (ng : ‖g‖^2 = a) (fg : ⟪f,g⟫ = a/4)
    (pg : ‖P g‖^2 = a/4) (qf : ‖Q f‖^2 = a/4)
    (L d : ℝ) (hL : 1 ≤ L) :
    let c := (L-1)*d
    ⟪x,y⟫ + L*c*(⟪x,f⟫+⟪y,g⟫) ≤
      L*((‖x‖^2+‖y‖^2)/2) + (L*c^2 + (c^2+(L-1)*d^2)/4)*a := by
  let c := (L-1)*d
  have h := squares (x-c • f) (y-c • g) (P g) (Q f) L d hL
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,nf,ng,pg,qf] at h
  rw [← hp.symm x,← hq.symm y,← hp.symm f,← hq.symm g,
    hx,hy,hf,hg,real_inner_comm y f,real_inner_comm f g,fg] at h
  unfold c at h
  dsimp only
  linarith only [h]

/-- The vectors x and y are accepted by the two single tests.
The vector z comes from the endpoint question. -/
theorem bell {P Q : E →ₗ[ℝ] E} (hp : Joint.Projection P) (hq : Joint.Projection Q)
    (x y z : E) (hx : P x = x) (hy : Q y = y)
    (pz : ‖P z‖^2 = ‖z‖^2/4) (qz : ‖Q z‖^2 = ‖z‖^2/4)
    (pq : ⟪P z,Q z⟫ = ‖z‖^2/16)
    (pp : ‖P (Q z)‖^2 = ‖z‖^2/16) (qq : ‖Q (P z)‖^2 = ‖z‖^2/16) :
    ⟪x,y⟫ + 2*(55/13)*(⟪x,z⟫+⟪y,z⟫) ≤
      (13/3)*((‖x‖^2+‖y‖^2)/2) + (55/13)^2*(129/520)*‖z‖^2 := by
  have scale (u : E) : ‖(2:ℝ) • u‖^2 = 4*‖u‖^2 := by
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  have h := translated (a := ‖z‖^2) hp hq x y ((2:ℝ) • P z) ((2:ℝ) • Q z) hx hy
    (by rw [map_smul,hp.idem]) (by rw [map_smul,hq.idem])
    (by rw [scale,pz]; ring) (by rw [scale,qz]; ring)
    (by rw [real_inner_smul_left,real_inner_smul_right,pq]; ring)
    (by rw [map_smul,scale,pp]; ring) (by rw [map_smul,scale,qq]; ring)
    (13/3) (99/338) (by norm_num)
  simp only [real_inner_smul_right,← hp.symm x,← hq.symm y,hx,hy] at h
  linarith only [h]

end Geometry

section Compression
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Keep the norm of the swapped projection rather than using only
its contractivity. Sum the two completed squares for each coordinate.
Here D = L^2 - 1/4 and L = 23/9. -/
theorem compressed {P Q : E →ₗ[ℝ] E} (hp : Joint.Projection P) (hq : Joint.Projection Q)
    (x y f g : E) {a : ℝ}
    (hx : P x = x) (hy : Q y = y) (hf : P f = f) (hg : Q g = g)
    (nf : ‖f‖^2 = a) (ng : ‖g‖^2 = a) (fg : ⟪f,g⟫ = a/4)
    (pg : ‖P g‖^2 = a/4) (qf : ‖Q f‖^2 = a/4)
    (py : ‖P y‖^2 = ‖y‖^2/4) (qx : ‖Q x‖^2 = ‖x‖^2/4) :
    ⟪x,y⟫ + (47/20)*(⟪x,f⟫+⟪y,g⟫) ≤
      (23/9)*((‖x‖^2+‖y‖^2)/2) + (47/20)^2*(909/2035)*a := by
  have pair (w t u v : E) : 0 ≤ ‖(23/9:ℝ) • w - t - (47/20:ℝ) • u‖^2 +
      (2035/324)*‖w - (3807/10175:ℝ) • ((23/9:ℝ) • u + v)‖^2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
  have r := pair x (P y) f (P g)
  have s := pair y (Q x) g (Q f)
  simp only [norm_sub_sq_real,norm_add_sq_real,inner_sub_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    nf,ng,pg,qf,py,qx] at r s
  rw [← hp.symm x,← hp.symm x,← hp.symm f,hp.symm y,hx,hf,fg] at r
  rw [← hq.symm y,← hq.symm y,← hq.symm g,hq.symm x,hy,hg,real_inner_comm f g,fg,
    real_inner_comm x y] at s
  linarith only [r,s]

theorem bellCompression {P Q : E →ₗ[ℝ] E} (hp : Joint.Projection P) (hq : Joint.Projection Q)
    (x y z : E) (hx : P x = x) (hy : Q y = y)
    (pz : ‖P z‖^2 = ‖z‖^2/4) (qz : ‖Q z‖^2 = ‖z‖^2/4)
    (pq : ⟪P z,Q z⟫ = ‖z‖^2/16)
    (pp : ‖P (Q z)‖^2 = ‖z‖^2/16) (qq : ‖Q (P z)‖^2 = ‖z‖^2/16)
    (py : ‖P y‖^2 = ‖y‖^2/4) (qx : ‖Q x‖^2 = ‖x‖^2/4) :
    ⟪x,y⟫ + 2*(47/20)*(⟪x,z⟫+⟪y,z⟫) ≤
      (23/9)*((‖x‖^2+‖y‖^2)/2) + (47/20)^2*(909/2035)*‖z‖^2 := by
  have scale (u : E) : ‖(2:ℝ) • u‖^2 = 4*‖u‖^2 := by
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  have h := compressed (a := ‖z‖^2) hp hq x y ((2:ℝ) • P z) ((2:ℝ) • Q z) hx hy
    (by rw [map_smul,hp.idem]) (by rw [map_smul,hq.idem])
    (by rw [scale,pz]; ring) (by rw [scale,qz]; ring)
    (by rw [real_inner_smul_left,real_inner_smul_right,pq]; ring)
    (by rw [map_smul,scale,pp]; ring) (by rw [map_smul,scale,qq]; ring)
    py qx
  simp only [real_inner_smul_right,← hp.symm x,← hq.symm y,hx,hy] at h
  linarith only [h]

end Compression

/-- This linear estimate is preserved by convex averages and limits. -/
def constraint (a b u m : ℝ) : Prop :=
  m + 4*(55/13)*u ≤ (13/3)*b + (55/13)^2*(129/520)*a

theorem upper {p a b u e m : ℝ}
    (hp : 2299558/10^6 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) (total : a+b=1/2)
    (first : (p-1)*a = 2*u+e) (second : (p-1)*b = 2*u+m)
    (he : e ≤ a/4) (extra : constraint a b u m) :
    a < 236104/10^6 := by
  unfold constraint at extra
  have low : (1299558/10^6-1/4)*a ≤ 2*u := by
    linarith only [first,he,mul_le_mul_of_nonneg_right hp ha]
  linarith only [total,second,low,extra,mul_le_mul_of_nonneg_right hp hb]

/-- This linear estimate is preserved by convex averages and limits. -/
def stronger (a b u m : ℝ) : Prop :=
  m + 4*(47/20)*u ≤ (23/9)*b + (47/20)^2*(909/2035)*a

theorem shifted {p a b u e m : ℝ}
    (hp : 229955863/10^8 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) (total : a+b=1/2)
    (first : (p-1)*a = 2*u+e) (second : (p-1)*b = 2*u+m)
    (he : e ≤ a/4) (extra : stronger a b u m) :
    a < 23498041/10^8 := by
  unfold stronger at extra
  have low : (129955863/10^8-1/4)*a ≤ 2*u := by
    linarith only [first,he,mul_le_mul_of_nonneg_right hp ha]
  linarith only [total,second,low,extra,mul_le_mul_of_nonneg_right hp hb]

end
end Cloning.SignedMass

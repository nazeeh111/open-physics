import CQC.WeylSquareCheck
import CQC.ScaleTransfer

/-! The seven-feature qutrit comparison in homogeneous trace coordinates. -/

noncomputable section
namespace CQC.Cover.Weyl.Rectangle
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Testing CQC.Cover.Physical.Bloch CQC.Cover.Boundary CQC.Cover.Packed CQC.Cover.Boxes CQC.Cover.Weyl.Square
open Letter

def x0 : Expr := Square.first
def z0 : Expr := Square.second
def mix : Expr := x0.jordan z0

def components : Fin 7 → Expr :=
  ![x0,z0,x0.times x0,z0.times z0,mix,x0.jordan mix,z0.jordan mix]

theorem components_mat (P A D : Mat B) (i : Fin 7) :
    (components i).mat P A D = features A D i := by
  have a : x0.mat P A D = A := Square.mat_first _ _ _
  have b : z0.mat P A D = D := Square.mat_second _ _ _
  have c : mix.mat P A D = symmProd A D := by rw [mix,Expr.mat_jordan,a,b]
  fin_cases i
  · exact a
  · exact b
  · exact congrArg₂ (· * ·) a a
  · exact congrArg₂ (· * ·) b b
  · exact c
  · exact congrArg₂ symmProd a c
  · exact congrArg₂ symmProd b c

def arithmetic (w : Coeffs) (N : Coeff) :=
  ∑ i, ∑ j, (N i j:ℂ)*symmetric w (components i) (components j)

def priced (w : Coeffs) (D : Coeff) :=
  ∑ i, ∑ j, (D i j:ℂ)*simpson w (components i) (components j)

def main (w : Coeffs) (N D : Coeff) (θ : ℝ) :=
  ent w [T,T] * (arithmetic w N - priced w D + θ * ent w [U,U] * Square.skewTerm w V)

variable {w : Coeffs} {C A D : Mat B}

theorem arithmetic_eq (h : w.represents (qroot C) A D) (hc : C.PosSemidef) (N : Coeff) :
    arithmetic w N = (Price.arithmetic C (features A D) N : ℂ)/3 := by
  simp only [arithmetic,Price.arithmetic,Price.pairSum,Price.second,symmetric_eval h hc,
    components_mat,Complex.ofReal_sum,Complex.ofReal_mul,sum_div,mul_div_assoc]

theorem priced_eq (h : w.represents (qroot C) A D) (hc : C.PosSemidef) (N : Coeff) :
    priced w N = (Price.priced C (features A D) N : ℂ)/3 := by
  simp only [priced,Price.priced,Price.pairSum,simpson,bil_two h hc,components_mat,
    Complex.ofReal_sum,Complex.ofReal_mul,sum_div,mul_div_assoc]

theorem main_eq (h : w.represents (qroot C) A D) (hc : C.PosSemidef) (ht : trace C = 1)
    (N F : Coeff) (θ : ℝ) :
    main w N F θ = (augmented C A D N F θ:ℂ)/9 := by
  have hu : ent w [U,U] = (normTrace A:ℂ) := by
    rw [← representation h,traceR,normTrace]
    simp [eval,triple]
  have hv : eval (qroot C) A D [V] = D := Square.mat_second _ _ _
  rw [main,ent_unit h hc ht,arithmetic_eq h hc,priced_eq h hc,hu,skew_lemma h hc hv,
    skewAt,augmented,core]
  push_cast
  ring

end CQC.Cover.Weyl.Rectangle
end

/-! From bounded or unbounded centered-coefficient inequalities to the physical qutrit comparisons. -/

noncomputable section
namespace CQC.Cover.Weyl.Rectangle
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Testing CQC.Cover.Physical.Bloch CQC.Cover.Boundary CQC.Cover.Packed CQC.Cover.Boxes CQC.Cover.Weyl.Square
open Letter

/-- The first score may be unrestricted. Both parameters of a finite band
are supplied explicitly, with no use of the positivity of the endpoints. -/
inductive Limit
| unbounded
| interval (low high : ℝ)

def Limit.test : Limit → (B → ℝ) → Prop
  | unbounded, _ => True
  | interval l r, f => ∀ i, l ≤ f i ∧ f i ≤ r

def Limit.bounds : Limit → (B → ℂ) → Prop
  | unbounded, _ => True
  | interval l r, f => inside l r f

theorem Limit.measure {a : Limit} {r : B} {f : B → ℝ} (h : a.test f) (hr : r*r = 1) :
    a.bounds (fourier r f) := by
  cases a with
  | unbounded => trivial
  | interval l b => exact fourier_inside hr h

theorem Limit.keep {a : Limit} {f : B → ℂ} (h : a.bounds f)
    {r : B} (hr : r*r = 1) (t : B) :
    a.bounds (fun j => phase (t*j)*f (r*j)) := by
  cases a with
  | unbounded => trivial
  | interval l b => exact ((show inside l b f from h).flip hr).shift t

structure LegalCoefficients (L R : Limit) (w : Coeffs) : Prop where
  centered : Centered w
  first : L.bounds w.f
  second : R.bounds w.g

theorem LegalCoefficients.move {L R : Limit} {w : Coeffs}
    (h : LegalCoefficients L R w) (s : Signs) (t : Index) :
    LegalCoefficients L R ((s.act w).rotate t) :=
  ⟨Square.move s t h.centered,Limit.keep h.first s.left t.1,Limit.keep h.second s.right t.2⟩

def Check (N F : Coeff) (θ : ℝ) (L R : Limit) :=
  ∀ w, LegalCoefficients L R w → 0 ≤ (main w N F θ).re

theorem Check.apply {N F : Coeff} {θ : ℝ} {L R : Limit} (e : Check N F θ L R) :
    Comparison N F θ L.test R.test := by
  intro X Y hp C hc ht a b ha hb hu hv
  obtain ⟨r,w,hr,hs,he,hf,hg⟩ := expansion hp (qroot_star hc)
    (likelihood_resolves X a) (likelihood_resolves Y b)
  have h0 := center_coeff he (by rwa [qroot_square hc]) (by rwa [qroot_square hc])
  have h1 : L.bounds w.f := by rw [hf];exact Limit.measure ha rfl
  have h2 : R.bounds w.g := by rw [hg];exact Limit.measure hb hr
  have hh := e w ⟨⟨hs,h0⟩,h1,h2⟩
  rw [main_eq he hc ht] at hh
  norm_num [Complex.div_re] at hh
  linarith only [hh]

def bandLimit (d e : ℝ) : Limit := .interval (-1-d-e) (1-d+e)

theorem bounded {N F : Coeff} {x z e : ℝ}
    (h : Check N F 0 (bandLimit x e) (bandLimit z e)) :
    Comparison N F 0 (Band x e) (Band z e) := h.apply

theorem unbounded {N F : Coeff} {θ z : ℝ}
    (h : Check N F θ .unbounded (bandLimit z 0)) :
    Comparison N F θ (fun _ => True) (Band z 0) := h.apply

theorem equal_main {w v : Coeffs} (h : ∀ t, w.value t = v.value t) (N F : Coeff) (θ : ℝ) :
    main w N F θ = main v N F θ := by
  have he : ent w = ent v := funext (fun t => by rw [ent,ent,h t])
  have hd : direct w = direct v := by unfold direct;rw [he]
  have ht : through w = through v := by unfold through;rw [he]
  have hs : Square.paired w = Square.paired v := by unfold Square.paired;rw [hd,ht]
  simp only [main,arithmetic,priced,Square.skewTerm,Square.symmetric,reading,simpson,he,hd,ht,hs]

theorem orbit_main (w : Coeffs) (N F : Coeff) (θ : ℝ) :
    orbitSum (fun v => main v N F θ) w = 36*main w N F θ := by
  have e (s : Signs) (u : Index) : main ((s.act w).rotate u) N F θ = main w N F θ :=
    equal_main (fun t => (Coeffs.rotate_value _ u t).trans (s.act_value w t)) N F θ
  simp only [orbitSum,e,sum_const,card_univ,Fintype.card_bool,Fintype.card_prod,
    Fintype.card_fin,Index,B,nsmul_eq_mul]
  norm_num
  ring

end CQC.Cover.Weyl.Rectangle
end

/-! Positive changes of score units and the final test on the transformed rectangle. -/

noncomputable section
namespace CQC.Cover.Weyl.Rectangle
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Testing CQC.Cover.Physical.Bloch CQC.Cover.Boundary CQC.Cover.Packed CQC.Cover.Boxes CQC.Cover.Weyl.Square
def Limit.divide (s : ℝ) : Limit → Limit
  | .unbounded => .unbounded
  | .interval l r => .interval (l/s) (r/s)

theorem Limit.divide_test {s : ℝ} (hs : 0 < s) {L : Limit} {a : B → ℝ}
    (ha : L.test a) : (L.divide s).test (fun i => s⁻¹ * a i) := by
  cases L with
  | unbounded => trivial
  | interval l r =>
    intro i
    change l / s ≤ s⁻¹ * a i ∧ s⁻¹ * a i ≤ r / s
    rw [← div_eq_inv_mul]
    exact ⟨div_le_div_of_nonneg_right (ha i).1 hs.le,div_le_div_of_nonneg_right (ha i).2 hs.le⟩

theorem Check.transfer {N F : Coeff} {θ s t : ℝ} {L R : Limit}
    (hs : 0 < s) (ht : 0 < t)
    (e : Check (rescale N s t) (rescale F s t) (θ*s^2*t^2) (L.divide s) (R.divide t)) :
    Comparison N F θ L.test R.test := by
  intro X Y hp C hc hm a b ha hb hu hv
  have h := e.apply hp hc hm _ _ (Limit.divide_test hs ha) (Limit.divide_test ht hb)
  rw [likelihood_scale,likelihood_scale] at h
  have g := h (by rw [CQC.Testing.Trial.exp_scale,hu,mul_zero]) (by rw [CQC.Testing.Trial.exp_scale,hv,mul_zero])
  rwa [← rescale_augmented,smul_inv_smul₀ hs.ne',smul_inv_smul₀ ht.ne'] at g

def Negative (L R : Limit) (p : Batch) :=
  ∀ w, LegalCoefficients L R w → (p.eval (capUnits.functional (lift w))).re ≤ 0

variable {L R : Limit}

theorem Negative.join {p r : Batch} (hp : Negative L R p) (hr : Negative L R r) :
    Negative L R (p.merge r) := by
  intro w hw
  rw [Batch.eval_merge,Complex.add_re]
  exact add_nonpos (hp w hw) (hr w hw)

theorem weaken {p : Batch} (h : Minus p) : Negative L R p := fun w hw => h w hw.centered

theorem prove_check {N D : Coeff} {θ m : ℝ} (hm : 0 < m)
    {b r : Batch} {l : List TraceRow}
    (he : ∀ v, total l v = -(m:ℂ)*main v N D θ)
    (hl : Encoded l r) (hb : Negative L R b)
    {q : Plan} (hq : q.accepts (r.merge b) = true) : Check N D θ L R := by
  intro w hw
  have hx := q.balance hq (capUnits.respects (lift w))
  have hh : orbitSum (total l) w = -(m:ℂ) * orbitSum (fun v => main v N D θ) w := by
    rw [← orbit_mul]
    exact orbit_congr _ he
  rw [Batch.eval_merge,hl w,hh,neg_mul,neg_neg,orbit_main] at hx
  have ho : (36:ℂ) = ((36:ℝ):ℂ) := by norm_num
  rw [ho,← mul_assoc,← Complex.ofReal_mul] at hx
  have ha := congrArg Complex.re hx
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,Complex.zero_re] at ha
  apply nonneg_of_mul_nonneg_right _ (mul_pos hm (show (0:ℝ)<36 by norm_num))
  linarith only [ha,hb w hw]

end CQC.Cover.Weyl.Rectangle
end

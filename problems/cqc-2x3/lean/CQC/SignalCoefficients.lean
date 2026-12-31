import CQC.SignalBlocks

/-! Both translates as explicit real polynomials. In the joint spectrum
the two identically zero eigenvalues contribute precisely the factor t².
Only the trace overlap changes when one hidden sign is reversed. -/
noncomputable section
namespace CQC.TwoSignals.Blocks
open Matrix CQC.Cover.Physical
open scoped Matrix ComplexOrder Kronecker
set_option maxHeartbeats 9000000
set_option maxRecDepth 16384

noncomputable def small (p u v w t : ℝ) := t^2+t+u+v+p*(1-p)-w
def large (p u v w t : ℝ) :=
  t^2*(t^4+t^3+(u+v+p*(1-p)-w/3)*t^2+2/3*(p*v+(1-p)*u)*t+4/9*u*v)

theorem expand (C D : Mat (Fin 2)) {p u v w t : ℝ}
    (h₁ : trace C = (p:ℂ)) (h₂ : trace D = ((1-p:ℝ):ℂ))
    (h₃ : det C = (u:ℂ)) (h₄ : det D = (v:ℂ)) (h₅ : trace (C*D) = (w:ℂ))
    (hp : 0 ≤ p) (hu : 0 ≤ u) (ht : 0 < t) :
    det ((t:ℂ) • (1 : Mat (Fin 2)) + (C+D)) = (small p u v w t : ℂ) ∧
    det ((t:ℂ) • (1 : Mat AB) + (C ⊗ₖ basisLabel + D ⊗ₖ flatLabel)) =
      (large p u v w t : ℂ) := by
  have h : det ((t:ℂ) • (1 : Mat (Fin 2)) + C) ≠ 0 := by
    rw [two,h₁,h₃,← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_add,
      ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  constructor
  · rw [two,trace_add,pair_det,h₁,h₂,h₃,h₄,h₅,small]
    push_cast
    ring
  rw [compress (Complex.ofReal_ne_zero.mpr ht.ne'),eliminate C D _ h,quartic,
    h₁,h₂,h₃,h₄,h₅,large]
  push_cast
  ring

def volume (a b y p : ℝ) := p^2*((1-a^2-b^2-y^2)/4)
def coupling (a b c d y z p : ℝ) := p*(1-p)*overlap a b c d y z

theorem spin_volume (a b y p : ℝ) :
    det (p • spin a b y) = (volume a b y p : ℂ) := by
  have e : det (spin a b y) = (((1-a^2-b^2-y^2)/4:ℝ):ℂ) := by
    apply Complex.ext <;> simp only [Complex.ofReal_re,Complex.ofReal_im] <;>
      norm_num [Matrix.det_fin_two,spin,Complex.mul_re,Complex.mul_im] <;> ring
  rw [show p • spin a b y = (p:ℂ) • spin a b y by
    ext i j : 1
    simp [Complex.real_smul],Matrix.det_smul,e,volume,Fintype.card_fin]
  simp only [Complex.ofReal_mul,Complex.ofReal_pow]

theorem preparation (a b c d y z : ℝ) {p t : ℝ}
    (ha : a^2+b^2+y^2 ≤ 1) (hp : 0 ≤ p) (ht : 0 < t) :
    let M := prepare a b c d p (y,z)
    let u := volume a b y p
    let v := volume c d z (1-p)
    let w := coupling a b c d y z p
    det ((t:ℂ) • (1 : Mat (Fin 2)) + redA M) = (small p u v w t : ℂ) ∧
    det ((t:ℂ) • (1 : Mat AB) + M) = (large p u v w t : ℂ) := by
  have hu : 0 ≤ volume a b y p :=
    mul_nonneg (sq_nonneg _) (div_nonneg (by linarith only [ha]) (by norm_num))
  have scale (k : ℝ) (M : Mat (Fin 2)) (L : Mat B) :
      k • (M ⊗ₖ L) = (k • M) ⊗ₖ L := by
    ext ⟨i,j⟩ ⟨r,s⟩ : 1
    simp [Complex.real_smul,mul_assoc]
  have cross : trace ((p • spin a b y)*((1-p) • spin c d z)) = (coupling a b c d y z p:ℂ) := by
    rw [Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,spin_pair]
    simp [coupling,Complex.real_smul,mul_assoc]
  have h := expand (p • spin a b y) ((1-p) • spin c d z)
    (by simp [spin_trace,Complex.real_smul]) (by simp [spin_trace,Complex.real_smul])
    (spin_volume _ _ _ _) (spin_volume _ _ _ _) cross hp hu ht
  dsimp only
  rw [(marginals _ _ _ _ _ _).1]
  have pair : prepare a b c d p (y,z) =
      (p • spin a b y) ⊗ₖ basisLabel + ((1-p) • spin c d z) ⊗ₖ flatLabel := by
    unfold prepare mixture
    rw [scale,scale]
  rw [pair]
  exact h

theorem upper (a b c d y z p t : ℝ) :
    small p (volume a b y p) (volume c d z (1-p)) (coupling a b c d y z p) t ≤ (t+1/2)^2 := by
  unfold small coupling overlap volume
  linarith only [sq_nonneg (p*a+(1-p)*c),sq_nonneg (p*b+(1-p)*d),sq_nonneg (p*y+(1-p)*z)]

theorem lower {p u v w t : ℝ}
    (hp : 0 ≤ p) (hq : p ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (ht : 0 < t) :
    t^4 * small p u v w t ≤ large p u v w t := by
  have hq' := sub_nonneg.mpr hq
  rw [← sub_nonneg,show large p u v w t - t^4 * small p u v w t =
    t^2*(2/3*w*t^2+2/3*(p*v+(1-p)*u)*t+4/9*u*v) by unfold large small; ring]
  positivity

end CQC.TwoSignals.Blocks
#print axioms CQC.TwoSignals.Blocks.expand
#print axioms CQC.TwoSignals.Blocks.spin_volume
#print axioms CQC.TwoSignals.Blocks.preparation
#print axioms CQC.TwoSignals.Blocks.upper
#print axioms CQC.TwoSignals.Blocks.lower

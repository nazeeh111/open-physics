import CQC.TrineAtom
import CQC.TrineBasis

/-! Evaluate one diagonal Born probability of a paired sector.
The transverse amplitude may be zero, in which case any unit phase
can be used. This includes the axis of the first basis. -/
open Matrix CQC.Cover.Physical
open scoped ComplexConjugate Matrix ComplexOrder
noncomputable section
namespace CQC.Trine
set_option maxHeartbeats 4200000

theorem polar (z : ℂ) : ∃ (y : ℝ) (c : ℂ), Complex.normSq c = 1 ∧
    y^2 = Complex.normSq z ∧ z = (y : ℂ)*c := by
  by_cases h : z=0
  · subst z
    exact ⟨0,1,by simp,by simp,by simp⟩
  have p : 0 < Complex.normSq z := Complex.normSq_pos.mpr h
  have t : 0 < ‖z‖ := norm_pos_iff.mpr h
  refine ⟨‖z‖,z/(‖z‖ : ℂ),?_,Complex.sq_norm z,?_⟩
  · rw [Complex.normSq_div,Complex.normSq_ofReal,← sq,Complex.sq_norm,div_self p.ne']
  · exact (mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr t.ne')).symm

structure Direction (a b : ℂ) where
  x : ℝ
  y : ℝ
  unit : ℂ
  axis : x^2+y^2=1
  phase : Complex.normSq unit=1
  axis_eq : x=Complex.normSq a-Complex.normSq b
  transverse_eq : 2*conj a*b=(y:ℂ)*unit

theorem direction {a b : ℂ} (he : Complex.normSq a + Complex.normSq b=1) :
    Nonempty (Direction a b) := by
  obtain ⟨y,c,hc,hp,hr⟩ := polar (2*conj a*b)
  refine ⟨⟨Complex.normSq a-Complex.normSq b,y,c,?_,hc,rfl,hr⟩⟩
  rw [hp,map_mul,map_mul,Complex.normSq_conj]
  have q : Complex.normSq 2 = 4 := by norm_num [Complex.normSq_apply]
  rw [q]
  have h := congrArg (fun u : ℝ => u^2) he
  dsimp only at h
  linarith only [h]

variable {a b : ℂ}

def amplitude (D : Sector) (a b u v : ℂ) :=
    conj (a*u)*D.kernel 0 0*(a*u) + conj (a*u)*D.kernel 0 1*(b*v) +
    conj (b*v)*D.kernel 1 0*(a*u) + conj (b*v)*D.kernel 1 1*(b*v)

def ph (T : Direction a b) (D : Sector) (u v : ℂ) :=
  T.unit*D.unit*3*(v*conj u)

theorem cross_term (T : Direction a b) (D : Sector) (u v : ℂ) :
    conj (a*u)*D.kernel 0 1*(b*v) =
      ((D.weight*D.s*T.y/12 : ℝ) : ℂ)*ph T D u v := by
  change conj (a*u)*(((D.weight*D.s/2 : ℝ) : ℂ)*D.unit)*(b*v) = _
  unfold ph
  rw [map_mul]
  push_cast
  linear_combination ((D.weight:ℂ)*D.s*D.unit*v*conj u/4)*T.transverse_eq

theorem diagonal_term (p : ℝ) (a u : ℂ) :
    conj (a*u)*(p:ℂ)*(a*u) = ((p*Complex.normSq a*Complex.normSq u : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul,Complex.ofReal_mul,← Complex.mul_conj a,← Complex.mul_conj u,map_mul]
  ring

theorem evaluate (T : Direction a b) (D : Sector) {u v : ℂ}
    (ha : Complex.normSq a + Complex.normSq b=1)
    (hu : Complex.normSq u=1/3) (hv : Complex.normSq v=1/3) :
    (amplitude D a b u v).re =
      D.weight * ((1+readout D.m D.s T.x T.y (ph T D u v).re)/6) := by
  have e : conj (b*v)*D.kernel 1 0*(a*u) =
      conj (conj (a*u)*D.kernel 0 1*(b*v)) := by
    change conj (b*v)*(((D.weight*D.s/2 : ℝ) : ℂ)*conj D.unit)*(a*u) =
      conj (conj (a*u)*(((D.weight*D.s/2 : ℝ) : ℂ)*D.unit)*(b*v))
    simp only [map_mul,starRingEnd_self_apply,Complex.conj_ofReal]
    ring
  have q : D.kernel 0 0 = ((D.weight*((1+D.m)/2) : ℝ) : ℂ) := rfl
  have r : D.kernel 1 1 = ((D.weight*((1-D.m)/2) : ℝ) : ℂ) := rfl
  rw [amplitude,e,cross_term T,q,r,diagonal_term,diagonal_term,hu,hv]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.conj_re,Complex.mul_re,
    Complex.ofReal_im,zero_mul,sub_zero,readout,T.axis_eq]
  linear_combination D.weight/6*ha

#print axioms polar
#print axioms direction
#print axioms cross_term
#print axioms evaluate
end CQC.Trine

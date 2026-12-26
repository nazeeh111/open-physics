import CQC.WeylCap

/-! The input frames are arbitrary, including degenerate eigenspaces.
These checks include the empty word and the constant Fourier terms. -/
noncomputable section
namespace CQC.WeylAudit
open CQC.Cover CQC.Cover.Weyl CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

example : doubleCos [] = 2 := by decide
example (i : Index) : doubleCos [i, -i] = 2 := by rw [pair_cos,if_pos rfl]
example : doubleCos [(1,0),(0,1),(2,2)] = -1 := by decide
example : doubleCos [(1,0),(0,1)] = 0 := by decide

example (a : B → ℝ) (i : B) :
    readout (fourier 1 a) i = (a i : ℂ) := by
  simpa only [one_mul] using character_read (r := 1) rfl a i

example : localizer (-2) (1/100) (fun _ => 0) = 1/50 := by
  norm_num [localizer]

theorem direct {P F G : Mat B} (hp : P.IsHermitian) {X Y : Frame B} (hb : unbiased X Y)
    {a b : B → ℝ} (hf : Resolves F X a) (hg : Resolves G Y b) :
    ∃ w : Coeffs, w.symmetric ∧ ∀ t : List Letter,
      3*w.value t = 2*((trace (t.map (triple P F G)).prod).re : ℂ) := by
  obtain ⟨_,w,_,hs,h,_⟩ := expansion hb hp hf hg
  exact ⟨w,hs,h⟩

end CQC.WeylAudit

#print axioms CQC.Cover.Weyl.choose_orientation
#print axioms CQC.Cover.Weyl.Orientation.product
#print axioms CQC.Cover.Weyl.Orientation.expand
#print axioms CQC.Cover.Weyl.Orientation.trace_formula
#print axioms CQC.Cover.Weyl.expansion
#print axioms CQC.Cover.Weyl.Coeffs.unit_trace
#print axioms CQC.Cover.Weyl.Signs.act_value
#print axioms CQC.Cover.Weyl.phase_average
#print axioms CQC.Cover.Weyl.translation_localizer
#print axioms CQC.Cover.Weyl.polynomial_eq
#print axioms CQC.Cover.Weyl.orbit_value
#print axioms CQC.Cover.Weyl.Test.endpoint
#print axioms CQC.Cover.Weyl.physical_cap
#print axioms CQC.WeylAudit.direct

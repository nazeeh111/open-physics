import CQC.CoverRegions

/-! Apply the supporting-plane theorem to explicit matrix hypotheses. The
last example specializes a checked corner to a rational subregion. -/

noncomputable section
open Matrix CQC.Entropy CQC.Cover.Physical CQC.Cover.Geometry CQC.Cover.Margin
open scoped Matrix ComplexOrder Kronecker

namespace CQC.PlaneAudit

variable {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ} {Q R : Setting}

def absoluteBias (S : Setting) (M : Mat AB) :=
  |(∑ j, bornTable S M 0 j) - (∑ j, bornTable S M 1 j)|

theorem corner121 : margin (coord 64467174) (coord 66000000) := by
  let i : Fin strips.length := ⟨121,by decide +kernel⟩
  have h := right_margin (strips.get i) (List.get_mem _ _)
  have e : (strips.get i).edge = 64467174 := by decide +kernel
  have l : (strips.get i).low = 66000000 := by decide +kernel
  have u : (strips.get i).high = 67000000 := by decide +kernel
  rw [e,l,u] at h
  exact h.resolve_left (by decide)

theorem statement (hs : M.PosSemidef) (ht : M.trace = 1)
    (ha : ∀ i j, Complex.normSq ((star (Q.first : Mat (Fin 2)) * (R.first : Mat (Fin 2))) i j) = 1/2)
    (hx : 13/20 ≤ min (absoluteBias Q M) (absoluteBias R M))
    (hz : 33/50 ≤ max (absoluteBias Q M) (absoluteBias R M)) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M := by
  have hq : unbiased Q.first R.first := by simpa [unbiased,CQC.Cover.Physical.A] using ha
  apply plane_inequality hq ⟨hs,ht⟩ corner121
  · apply le_trans (by norm_num [coord] : coord 64467174 ≤ 13/20)
    simpa only [smallMean,CQC.Cover.Boundary.mean,Finset.sum_sub_distrib,absoluteBias] using hx
  · apply le_trans (by norm_num [coord] : coord 66000000 ≤ 33/50)
    simpa only [largeMean,CQC.Cover.Boundary.mean,Finset.sum_sub_distrib,absoluteBias] using hz

theorem exact_field :
    ∀ a b : ℝ, margin a b → ∀ x z : ℝ, a ≤ x → b ≤ z → x ≤ z →
    x^2+z^2 < 1 → CQC.Cover.Application.target x z :=
  CQC.Cover.Application.support_region

end CQC.PlaneAudit

#print axioms CQC.PlaneAudit.corner121
#print axioms CQC.PlaneAudit.statement
#print axioms CQC.PlaneAudit.exact_field
#print axioms CQC.Cover.Physical.plane_quantitative
#print axioms CQC.Cover.Application.strict_on_plane
#print axioms CQC.Cover.Application.from_remaining

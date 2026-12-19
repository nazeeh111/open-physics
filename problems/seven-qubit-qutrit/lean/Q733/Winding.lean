import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Ring

/-! The winding obstruction in the coordinate choices for the five-
and seven-site calculations. The argument uses local logarithms
on a compact cylinder. -/

namespace Q733.Winding
noncomputable section
open Filter Set
open scoped Topology Real
set_option maxHeartbeats 700000

variable {S : Type*} [TopologicalSpace S]

def HasLog (f : S → ℂ) : Prop :=
  ∃ g : S → ℂ, Continuous g ∧ ∀ z, Complex.exp (g z) = f z

/-- Existence of a single-valued logarithm is constant along a homotopy
of nonvanishing complex functions on a circle. -/
theorem propagate [CompactSpace S] (f : ℝ × S → ℂ) (hc : Continuous f) (hn : ∀ p, f p ≠ 0)
    (x y : ℝ) :
    HasLog (fun z => f (x, z)) ↔ HasLog (fun z => f (y, z)) := by
  have loc : IsLocallyConstant (fun t : ℝ => HasLog (fun z => f (t, z))) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro r
    let g := fun p : ℝ × S => f p / f (r,p.2)
    have hg : Continuous g :=
      hc.div (hc.comp (continuous_const.prodMk continuous_snd)) (fun p => hn (r,p.2))
    have sub : ({r} : Set ℝ) ×ˢ (univ : Set S) ⊆ g ⁻¹' Complex.slitPlane := by
      rintro ⟨t,z⟩ ⟨ht,_⟩
      obtain rfl : t = r := ht
      change f (t,z) / f (t,z) ∈ Complex.slitPlane
      rw [div_self (hn _)]
      exact Complex.one_mem_slitPlane
    obtain ⟨U,V,hU,_,hu,hv,h⟩ := generalized_tube_lemma isCompact_singleton
      isCompact_univ (Complex.isOpen_slitPlane.preimage hg) sub
    filter_upwards [hU.mem_nhds (hu (mem_singleton r))] with t ht
    let a := fun z : S => Complex.log (g (t,z))
    have ha : Continuous a := by
      have hz : Continuous (fun z : S => g (t,z)) :=
        hg.comp (continuous_const.prodMk continuous_id)
      exact hz.clog (fun z => h (show (t,z) ∈ U ×ˢ V from ⟨ht,hv (mem_univ z)⟩))
    have he (z : S) : Complex.exp (a z) = f (t,z) / f (r,z) :=
      Complex.exp_log (div_ne_zero (hn _) (hn _))
    apply propext
    constructor
    · rintro ⟨b,hb,e⟩
      refine ⟨fun z => b z - a z,hb.sub ha,fun z => ?_⟩
      rw [Complex.exp_sub,e,he]
      exact div_div_cancel₀ (hn _)
    · rintro ⟨b,hb,e⟩
      refine ⟨fun z => a z + b z,ha.add hb,fun z => ?_⟩
      rw [Complex.exp_add,he,e]
      exact div_mul_cancel₀ _ (hn _)
  exact iff_of_eq (loc.apply_eq_of_preconnectedSpace x y)

theorem constant_lift (g : ℝ → ℂ) (hg : Continuous g) (c : ℂ)
    (he : ∀ t, Complex.exp (g t) = c) : IsLocallyConstant g := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have h : Continuous (fun y => (g y - g x).im) :=
    Complex.continuous_im.comp (hg.sub continuous_const)
  have hm : x ∈ (fun y => (g y - g x).im) ⁻¹' Ioo (-π) π := by
    simp [Real.pi_pos]
  filter_upwards [(isOpen_Ioo.preimage h).mem_nhds hm] with y hy
  change (g y - g x).im ∈ Ioo (-π) π at hy
  have eq : Complex.exp (g y - g x) = 1 := by
    rw [Complex.exp_sub,he,← he x,div_self (Complex.exp_ne_zero _)]
  have e := Complex.log_exp hy.1 hy.2.le
  rw [eq,Complex.log_one] at e
  exact sub_eq_zero.mp e.symm

/-- A nonzero boundary frequency obstructs a nonvanishing extension
whose initial circle is constant. -/
theorem zero [CompactSpace S] (f : ℝ × S → ℂ) (hc : Continuous f)
    (p : ℝ → S) (hp : Continuous p) (hp0 : p (2*π) = p 0)
    (c d : ℂ) (n : ℝ) (hn : n ≠ 0)
    (start : ∀ z, f (0,z) = d)
    (boundary : ∀ t : ℝ, f (1,p t) =
      c * Complex.exp (n * (t : ℂ) * Complex.I)) :
    ∃ p, f p = 0 := by
  by_contra! h
  have h0 : HasLog (fun z => f (0,z)) := by
    have hd : d ≠ 0 := (start (p 0)) ▸ h (0,p 0)
    exact ⟨fun _ => Complex.log d,continuous_const,fun z =>
      (Complex.exp_log hd).trans (start z).symm⟩
  obtain ⟨g,hg,eg⟩ := (propagate f hc h 0 1).mp h0
  let w := fun t : ℝ => (n : ℂ) * t * Complex.I
  have hw : Continuous w :=
    (continuous_const.mul Complex.continuous_ofReal).mul continuous_const
  have eq (t : ℝ) : Complex.exp (g (p t) - w t) = c := by
    rw [Complex.exp_sub,eg]
    change f (1,p t) / Complex.exp (w t) = c
    rw [boundary]
    exact mul_div_cancel_right₀ c (Complex.exp_ne_zero _)
  have loc := constant_lift _ ((hg.comp hp).sub hw) c eq
  have e := loc.apply_eq_of_preconnectedSpace (2 * π) 0
  change g (p (2*π)) - w (2*π) = g (p 0) - w 0 at e
  rw [hp0] at e
  have z : w (2*π) = 0 := by
    have t : w 0 = 0 := by simp [w]
    exact (sub_right_inj.mp e).trans t
  have a : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  have b : ((2*π : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_pos.ne')
  exact (mul_ne_zero (mul_ne_zero a b) Complex.I_ne_zero) z

/-- A vanishing two-by-two coordinate determinant permits a nonzero
combination killing both coordinates of one vector. -/
theorem two_rows (a b c d : ℂ) (h : a*d - b*c = 0) :
    ∃ u v : ℂ, (u ≠ 0 ∨ v ≠ 0) ∧ a*u+b*v = 0 ∧ c*u+d*v = 0 := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      by_cases hd : d = 0
      · exact ⟨0,1,Or.inr one_ne_zero,by simp,by simp [hd]⟩
      · exact ⟨d,-c,Or.inl hd,by simp,by ring⟩
    · have hc : c = 0 := (mul_eq_zero.mp (by simpa using h : b*c = 0)).resolve_left hb
      exact ⟨1,0,Or.inl one_ne_zero,by simp,by simp [hc]⟩
  · refine ⟨-b,a,Or.inr ha,by ring,?_⟩
    calc c * -b + d * a = a*d - b*c := by ring
         _ = 0 := h

end
end Q733.Winding

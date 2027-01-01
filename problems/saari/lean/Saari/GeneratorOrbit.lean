import Saari.FourGram
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall

/-!
# A single Newtonian state with a compatible angular velocity

The difference between the physical flow direction and the infinitesimal
rotation solves a linear equation with continuous coefficients along the
observed trajectory. A zero at one instant propagates in both directions.
-/

noncomputable section
open Set
open scoped RealInnerProductSpace NNReal
namespace Saari.Mechanics

section Linear
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Set ℝ} {f : ℝ → F} {A : ℝ → F →L[ℝ] F} {u t : ℝ}

theorem zero_linear_motion (hs : Convex ℝ s) (hA : ContinuousOn A s)
    (hd : ∀ r ∈ s, HasDerivWithinAt f (A r (f r)) s r)
    (hu : u ∈ s) (hf : f u = 0) (ht : t ∈ s) : f t = 0 := by
  have hsub : uIcc u t ⊆ s := by
    rw [← segment_eq_uIcc]
    exact hs.segment_subset hu ht
  obtain ⟨C,hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hA.mono hsub)
  have hb (r : ℝ) (hr : r ∈ uIcc u t) :
      LipschitzOnWith (Real.toNNReal C) (A r) univ :=
    ((A r).lipschitz.weaken (show ‖A r‖₊ ≤ Real.toNNReal C by
      change (‖A r‖ : ℝ) ≤ ↑(Real.toNNReal C)
      exact (hC r hr).trans (Real.le_coe_toNNReal C))).lipschitzOnWith
  have hc : ContinuousOn f (uIcc u t) :=
    fun r hr => ((hd r (hsub hr)).mono hsub).continuousWithinAt
  rcases le_total u t with h|h
  · rw [uIcc_of_le h] at hsub hb hc
    have hz := ODE_solution_unique_of_mem_Icc_right
      (v := fun r => A r) (s := fun _ => univ) (f := f) (g := fun _ => 0)
      (fun r hr => hb r (Ico_subset_Icc_self hr)) hc
      (fun r hr => ((hd r (hsub (Ico_subset_Icc_self hr))).mono hsub).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hr)) (fun _ _ => mem_univ _) continuousOn_const
      (fun r _ => by simpa only [map_zero] using hasDerivWithinAt_const r (Ici r) (0 : F))
      (fun _ _ => mem_univ _) hf
    exact hz (right_mem_Icc.mpr h)
  · rw [uIcc_of_ge h] at hsub hb hc
    have hz := ODE_solution_unique_of_mem_Icc_left
      (v := fun r => A r) (s := fun _ => univ) (f := f) (g := fun _ => 0)
      (fun r hr => hb r (Ioc_subset_Icc_self hr)) hc
      (fun r hr => ((hd r (hsub (Ioc_subset_Icc_self hr))).mono hsub).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem hr)) (fun _ _ => mem_univ _) continuousOn_const
      (fun r _ => by simpa only [map_zero] using hasDerivWithinAt_const r (Iic r) (0 : F))
      (fun _ _ => mem_univ _) hf
    exact hz (left_mem_Icc.mpr h)

end Linear

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : Set ℝ} {q v : ℝ → ι → E} {m : ι → ℝ} {G t : ℝ}

theorem acceleration_C1 (G : ℝ) (m : ι → ℝ) {x : ι → E} (hx : Function.Injective x) :
    ContDiffAt ℝ 1 (acceleration G m) x := by
  refine contDiffAt_pi.mpr fun i => ?_
  unfold acceleration
  refine ContDiffAt.sum (f := fun j (y : ι → E) => (-(G * m j) / ‖y i - y j‖ ^ 3) • (y i - y j))
    fun j _ => ?_
  by_cases hij : i = j
  · subst j
    simp only [sub_self, smul_zero]
    exact contDiffAt_const
  have he := contDiffAt_pi.mp (show ContDiffAt ℝ 1 (fun y : ι → E => y) x from contDiffAt_id)
  have h : ContDiffAt ℝ 1 (fun y : ι → E => y i - y j) x := (he i).sub (he j)
  have h0 := sub_ne_zero.mpr (hx.ne hij)
  exact (contDiffAt_const.div ((h.norm ℝ h0).pow 3)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr h0))).smul h

/-- Infinitesimal covariance of the Newtonian acceleration. -/
theorem acceleration_skew (G : ℝ) (m : ι → ℝ) {x : ι → E} (hx : Function.Injective x)
    (A : E →L[ℝ] E) (hA : ∀ a b, ⟪A a,b⟫ = -⟪a,A b⟫) :
    fderiv ℝ (acceleration G m) x (fun i => A (x i)) = fun i => A (acceleration G m x i) := by
  let y (r : ℝ) (i : ι) := x i + r • A (x i)
  have h0 : y 0 = x := by funext i; simp [y]
  have hd (i : ι) : HasDerivAt (fun r => y r i) (A (x i)) 0 := by
    simpa only [y, one_smul] using
      (((hasDerivAt_id' (0 : ℝ)).smul_const (A (x i))).const_add (x i))
  have he : HasDerivAt y (fun i => A (x i)) 0 := hasDerivAt_pi.mpr hd
  have hc := (acceleration_C1 G m (x := y 0) (h0.symm ▸ hx)).differentiableAt le_rfl
  have hs := hc.hasFDerivAt.comp_hasDerivAt 0 he
  rw [h0] at hs
  refine hs.unique (hasDerivAt_pi.mpr fun i => ?_)
  change HasDerivAt (fun r => acceleration G m (y r) i) (A (acceleration G m x i)) 0
  simp only [acceleration, map_sum, map_smul, map_sub]
  refine HasDerivAt.sum (A := fun j r =>
    (-(G * m j) / ‖y r i - y r j‖ ^ 3) • (y r i - y r j)) fun j _ => ?_
  by_cases hij : i = j
  · subst j
    simp only [sub_self, smul_zero]
    exact hasDerivAt_const _ _
  have h := (hd i).sub (hd j)
  have hd' := inverse_norm_deriv (h.hasDerivWithinAt (s := univ))
    (by rw [h0]; exact sub_ne_zero.mpr (hx.ne hij))
  have ho : ⟪x i - x j, A (x i) - A (x j)⟫ = 0 := by
    rw [← map_sub]
    have ho := hA (x i - x j) (x i - x j)
    rw [real_inner_comm _ (A (x i - x j))] at ho
    linarith
  rw [h0,ho,neg_zero,zero_div,hasDerivWithinAt_univ] at hd'
  have hr := ((hd'.pow 3).const_mul (-(G*m j))).smul h
  simpa only [h0, inv_pow, div_eq_mul_inv, mul_zero, zero_smul, add_zero] using hr

def newtonField (G : ℝ) (m : ι → ℝ) (p : (ι → E) × (ι → E)) :=
  (p.2,acceleration G m p.1)

namespace SolutionOn

theorem propagate_generator (sol : SolutionOn G m S q v)
    (A : E →L[ℝ] E) (hA : ∀ a b, ⟪A a,b⟫ = -⟪a,A b⟫)
    (ht : t ∈ S) (hq : ∀ i, A (q t i) = v t i)
    (hv : ∀ i, A (v t i) = acceleration G m (q t) i) :
    ∀ r ∈ S, ∀ i, A (q r i) = v r i := by
  let y (r : ℝ) := (q r,v r)
  let w (r : ℝ) := (fun i => A (q r i),fun i => A (v r i))
  let F := newtonField (E := E) G m
  let B (r : ℝ) := fderiv ℝ F (y r)
  have hF (r : ℝ) (hr : r ∈ S) : ContDiffAt ℝ 1 F (y r) :=
    contDiffAt_snd.prodMk ((acceleration_C1 G m (sol.free r hr)).comp (y r) contDiffAt_fst)
  have hy (r : ℝ) (hr : r ∈ S) : HasDerivWithinAt y (F (y r)) S r :=
    (hasDerivWithinAt_pi.mpr (sol.dq r hr)).prodMk (hasDerivWithinAt_pi.mpr (sol.dv r hr))
  have hB : ContinuousOn B S := by
    intro r hr
    have hd := ((hF r hr).fderiv_right (m := 0) (by norm_num)).continuousAt
    exact hd.comp_continuousWithinAt (hy r hr).continuousWithinAt
  have hw (r : ℝ) (hr : r ∈ S) : HasDerivWithinAt w (B r (w r)) S r := by
    have ha := (acceleration_C1 G m (sol.free r hr)).differentiableAt le_rfl
    have hb := hasFDerivAt_snd (𝕜 := ℝ) (p := y r)
    have hc := ha.hasFDerivAt.comp (y r) (hasFDerivAt_fst (𝕜 := ℝ) (p := y r))
    have he : B r = _ := (hb.prodMk hc).fderiv
    rw [he]
    change HasDerivWithinAt w ((fun i => A (v r i)),
      fderiv ℝ (acceleration G m) (q r) (fun i => A (q r i))) S r
    rw [acceleration_skew G m (sol.free r hr) A hA]
    exact (hasDerivWithinAt_pi.mpr fun i => A.hasFDerivAt.comp_hasDerivWithinAt r
      (sol.dq r hr i)).prodMk (hasDerivWithinAt_pi.mpr fun i =>
      A.hasFDerivAt.comp_hasDerivWithinAt r (sol.dv r hr i))
  let z r := F (y r) - w r
  have hz (r : ℝ) (hr : r ∈ S) : HasDerivWithinAt z (B r (z r)) S r := by
    have hd := ((hF r hr).differentiableAt le_rfl).hasFDerivAt.comp_hasDerivWithinAt r (hy r hr)
    rw [show B r (z r) = B r (F (y r)) - B r (w r) from map_sub _ _ _]
    exact hd.sub (hw r hr)
  have hz0 : z t = 0 := sub_eq_zero.mpr (Prod.ext (funext fun i => (hq i).symm)
    (funext fun i => (hv i).symm))
  intro r hr i
  have eq := sub_eq_zero.mp (zero_linear_motion (A := B) (f := z) sol.interval hB hz ht hz0 hr)
  exact (congrFun (congrArg Prod.fst eq) i).symm

theorem rotating_of_fourGram [FiniteDimensional ℝ E] (sol : SolutionOn G m S q v)
    (ht : t ∈ S) (h : FourGram m (coupling G (centered m (q t)))
      (centered m (q t)) (centered m (v t))) : Rotating m S q v := by
  obtain ⟨A,hA,hq,hv⟩ := h.generator sol.mass (coupling_symm _ _)
  rw [spring_acceleration] at hv
  exact ⟨A,hA,sol.toCentered.propagate_generator A hA ht hq hv⟩

end SolutionOn
end Saari.Mechanics

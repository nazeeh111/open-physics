import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
A sharp differential inequality for measured heat.
The proof goes from the finite matrix heat flow through the two-profile
entropy calculation to the second derivative of the logarithm.
See theorem saglam. Extensions to general semigroups are in the paper.
-/
open Finset
noncomputable section
namespace MeasuredHeat

variable {ι : Type} [Fintype ι]

def gen (S : ι → ι → ℝ) (f : ι → ℝ) (i : ι) : ℝ := (∑ j, S i j * f j) - f i

/-- Matrix multiplication on column vectors as a continuous linear map. -/
def matOp (S : ι → ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    ∑ j, S i j • (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)

theorem matOp_apply (S : ι → ι → ℝ) (u : ι → ℝ) (i : ι) :
    matOp S u i = ∑ j, S i j * u j := by
  simp only [matOp, ContinuousLinearMap.pi_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- The heat operator exp(-t) exp(tS), on an arbitrary real column u. -/
def heat (S : ι → ι → ℝ) (u : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  Real.exp (-t) * NormedSpace.exp ℝ (t • matOp S) u i

theorem heat_zero (S : ι → ι → ℝ) (u : ι → ℝ) (i : ι) :
    heat S u 0 i = u i := by
  simp [heat]

theorem heat_add (S : ι → ι → ℝ) (u v : ι → ℝ) (t : ℝ) (i : ι) :
    heat S (u + v) t i = heat S u t i + heat S v t i := by
  simp [heat, map_add, mul_add]

theorem heat_smul (S : ι → ι → ℝ) (u : ι → ℝ) (a t : ℝ) (i : ι) :
    heat S (a • u) t i = a * heat S u t i := by
  simp [heat, map_smul]
  ring

theorem heat_linear (S : ι → ι → ℝ) (u v : ι → ℝ) (a b t : ℝ) (i : ι) :
    heat S (fun j => a * u j + b * v j) t i = a * heat S u t i + b * heat S v t i := by
  change heat S (a • u + b • v) t i = _
  rw [heat_add, heat_smul, heat_smul]

private theorem pow_apply_nonneg {S : ι → ι → ℝ} {u : ι → ℝ} {t : ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hu : ∀ i, 0 ≤ u i) (ht : 0 ≤ t) (n : ℕ) :
    ∀ i, 0 ≤ ((t • matOp S) ^ n) u i := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    intro i
    rw [pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
      Pi.smul_apply, smul_eq_mul, matOp_apply]
    exact mul_nonneg ht (Finset.sum_nonneg fun j _ => mul_nonneg (hS i j) (ih j))

theorem heat_lower {S : ι → ι → ℝ} {u : ι → ℝ} {t : ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hu : ∀ i, 0 ≤ u i) (ht : 0 ≤ t) (i : ι) :
    Real.exp (-t) * u i ≤ heat S u t i := by
  let A := t • matOp S
  have hh := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  have hv := (ContinuousLinearMap.apply ℝ (ι → ℝ) u).hasSum hh
  have hi := (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).hasSum hv
  have hs : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (A ^ n) u i)
      (NormedSpace.exp ℝ A u i) := by
    simpa only [ContinuousLinearMap.proj_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] using hi
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have h := le_hasSum hs 0 (fun n _ => mul_nonneg (by positivity)
    (pow_apply_nonneg hS hu ht n i))
  simpa [A] using h

theorem heat_nonneg {S : ι → ι → ℝ} {u : ι → ℝ} {t : ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hu : ∀ i, 0 ≤ u i) (ht : 0 ≤ t) (i : ι) :
    0 ≤ heat S u t i :=
  (mul_nonneg (Real.exp_pos _).le (hu i)).trans (heat_lower hS hu ht i)

theorem heat_pos {S : ι → ι → ℝ} {u : ι → ℝ} {t : ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hu : ∀ i, 0 < u i) (ht : 0 ≤ t) (i : ι) :
    0 < heat S u t i :=
  (mul_pos (Real.exp_pos _) (hu i)).trans_le (heat_lower hS (fun j => (hu j).le) ht i)

theorem heat_deriv (S : ι → ι → ℝ) (u : ι → ℝ) (t : ℝ) (i : ι) :
    HasDerivAt (fun s => heat S u s i) (gen S (heat S u t) i) t := by
  have hd := (hasDerivAt_exp_smul_const' (matOp S) t).clm_apply (hasDerivAt_const t u)
  simp only [map_zero, add_zero, ContinuousLinearMap.mul_apply] at hd
  have hi := hasDerivAt_pi.mp hd i
  have he := (((hasDerivAt_id' t).neg).exp).mul hi
  convert he using 1
  simp only [gen, heat, matOp_apply, Finset.mul_sum]
  rw [show (∑ j, S i j * (Real.exp (-t) * NormedSpace.exp ℝ (t • matOp S) u j)) =
        ∑ j, Real.exp (-t) * (S i j * NormedSpace.exp ℝ (t • matOp S) u j) by
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _]
  ring



private theorem mono_pos {u v : ℝ → ℝ}
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt u (v x) x)
    (hp : ∀ x : ℝ, 0 < x → 0 ≤ v x) :
    MonotoneOn u (Set.Ioi 0) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => hp x (interior_subset hx))

/-- The differential inequality and the sign of the logarithm on the
whole positive ray imply the sharp factor two. -/
theorem slope {f g h : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 < t → HasDerivAt f (g t) t)
    (hg : ∀ t : ℝ, 0 < t → HasDerivAt g (h t) t)
    (hn : ∀ t : ℝ, 0 < t → f t ≤ 0)
    (hi : ∀ t : ℝ, 0 < t → f t ≤ t * g t + t ^ 2 * h t)
    (t : ℝ) (ht : 0 < t) : 2 * f t ≤ t ^ 2 * h t := by
  let q : ℝ → ℝ := fun x => f x / x + g x
  have hq : MonotoneOn q (Set.Ioi 0) := by
    refine mono_pos (v := fun x => (g x * x - f x * 1) / x ^ 2 + h x)
      (fun x hx => ((hf x hx).div (hasDerivAt_id' x) hx.ne').add (hg x hx)) ?_
    intro x hx
    field_simp
    apply div_nonneg _ (sq_nonneg x)
    linarith only [hi x hx]
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun y => y * f y) (x * q x) x := by
    have he : x * q x = 1 * f x + x * g x := by
      dsimp [q]
      field_simp
      ring
    rw [he]
    exact (hasDerivAt_id' x).mul (hf x hx)
  have hqt : q t ≤ 0 := by
    apply le_of_not_gt
    intro hpos
    let A := t * q t
    have hA : 0 < A := mul_pos ht hpos
    have grow (x : ℝ) (hx : t ≤ x) : A ≤ x * q x :=
      mul_le_mul hx (hq ht (ht.trans_le hx) hx) hpos.le (ht.trans_le hx).le
    let s := t + (-t * f t / A + 1)
    have hs : t ≤ s := by
      have hx : 0 ≤ -t * f t / A :=
        div_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht.le) (hn t ht)) hA.le
      dsimp [s]
      linarith only [hx]
    have hm : A * (s - t) ≤ s * f s - t * f t := by
      apply (convex_Ici t).mul_sub_le_image_sub_of_le_deriv
        (f := fun y => y * f y)
        (fun x hx => (hd x (ht.trans_le hx)).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (ht.trans_le (interior_subset hx))).differentiableAt.differentiableWithinAt)
        _ t (le_refl t) s hs hs
      intro x hx
      have hxt : t ≤ x := interior_subset hx
      rw [(hd x (ht.trans_le hxt)).deriv]
      exact grow x hxt
    have he : A * (s - t) = -t * f t + A := by
      dsimp [s]
      field_simp
      ring
    have hs' := ht.trans_le hs
    linarith only [hm, he, hA, mul_nonpos_of_nonneg_of_nonpos hs'.le (hn s hs')]
  have hbound : f t + t * g t ≤ 0 := by
    have h0 := mul_nonpos_of_nonneg_of_nonpos ht.le hqt
    dsimp [q] at h0
    rwa [mul_add, mul_div_cancel₀ _ ht.ne'] at h0
  linarith only [hi t ht, hbound]

/-- The scalar logarithmic estimate for two positive masses on an edge. -/
theorem log_jump {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * (a - b) ^ 2 ≤ (a + b) * (a - b) * (Real.log a - Real.log b) := by
  let q : ℝ → ℝ := fun x => Real.log x - 2 * (x - b) / (x + b)
  have hq : MonotoneOn q (Set.Ioi 0) := by
    apply mono_pos (v := fun x => x⁻¹ - (2 * 1 * (x + b) - 2 * (x - b) * 1) / (x + b) ^ 2)
    · intro x hx
      exact (Real.hasDerivAt_log hx.ne').sub
        ((((hasDerivAt_id' x).sub_const b).const_mul 2).div
          ((hasDerivAt_id' x).add_const b) (add_pos hx hb).ne')
    · intro x hx
      have hxb := add_pos hx hb
      field_simp
      apply div_nonneg _ (mul_nonneg hx.le (sq_nonneg (x + b)))
      nlinarith only [sq_nonneg (x - b)]
  have hsgn : 0 ≤ (a - b) * (q a - q b) := by
    rcases le_total b a with h | h
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hq hb ha h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hq ha hb h))
  have hab := add_pos ha hb
  have he : (a + b) * ((a - b) * (q a - q b)) =
      (a + b) * (a - b) * (Real.log a - Real.log b) - 2 * (a - b) ^ 2 := by
    dsimp [q]
    rw [sub_self, mul_zero, zero_div, sub_zero]
    field_simp
    ring
  exact sub_nonneg.mp (he ▸ mul_nonneg hab.le hsgn :
    0 ≤ (a + b) * (a - b) * (Real.log a - Real.log b) - 2 * (a - b) ^ 2)



/-- Contribution of two opposite currents. -/
theorem edge_nonpos {A B d : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hedge : 2*(A-B)^2 ≤ (A+B)*(A-B)*(Real.log A - Real.log B)) :
    (A-B)*(Real.log B-Real.log A) + 4*(A-B)*d - 2*(A+B)*d^2 ≤ 0 := by
  apply nonpos_of_mul_nonpos_right _ (show 0 < A+B by positivity)
  nlinarith only [hedge, sq_nonneg ((A-B)-(A+B)*d)]

def flux (t f g r z F G R Z : ℝ) : ℝ :=
  (g*F-f*G)*(Real.log f-Real.log g-1) +
  4*t*(g*F*(r/f) - g*R) + 2*t*(G*r - g*R) +
  2*t^2*(G*z-g*Z-(f*G+g*F)*(r/f)^2+2*g*R*(r/f))

theorem pair_flux (t f g r z F G R Z : ℝ) (hf : 0 < f) (hg : 0 < g)
    (hF : 0 < F) (hG : 0 < G)
    (he : 2*(g*F-f*G)^2 ≤ (g*F+f*G)*(g*F-f*G)*(Real.log (g*F)-Real.log (f*G))) :
    flux t f g r z F G R Z + flux t F G R Z f g r z ≤ 0 := by
  have h := edge_nonpos (d := t * (r/f - R/F)) (mul_pos hg hF) (mul_pos hf hG) he
  rw [Real.log_mul hg.ne' hF.ne', Real.log_mul hf.ne' hG.ne'] at h
  unfold flux
  have er : r = f*(r/f) := (mul_div_cancel₀ r hf.ne').symm
  have eR : R = F*(R/F) := (mul_div_cancel₀ R hF.ne').symm
  generalize r/f = a at er h ⊢
  generalize R/F = b at eR h ⊢
  rw [er, eR]
  linarith only [h]

/-- Cell contribution to the entropy functional. -/
def entropyCell (t f g r z : ℝ) : ℝ :=
  f*g*(Real.log f-Real.log g) + 2*t^2*g*(r^2/f-z) - 2*t*g*r

theorem entropyCell_deriv {f g r z : ℝ → ℝ} {u w t : ℝ}
    (pf : 0 < f t) (pg : 0 < g t)
    (hf : HasDerivAt f (r t) t) (hg : HasDerivAt g (-u) t)
    (hr : HasDerivAt r (z t) t) (hz : HasDerivAt z w t) :
    HasDerivAt (fun s => entropyCell s (f s) (g s) (r s) (z s))
      (flux t (f t) (g t) (r t) (z t) (r t) u (z t) w) t := by
  have dt := hasDerivAt_id' t
  have d1 := (hf.mul hg).mul ((hf.log pf.ne').sub (hg.log pg.ne'))
  have d2 := (((dt.pow 2).const_mul 2).mul hg).mul
    (((hr.pow 2).div hf pf.ne').sub hz)
  have d3 := ((dt.const_mul 2).mul hg).mul hr
  unfold entropyCell
  apply ((d1.add d2).sub d3).congr_deriv
  unfold flux
  field_simp [pf.ne', pg.ne']
  ring


theorem expand_flux (S : ι → ι → ℝ) (t : ℝ) (f g r z : ι → ℝ) (i : ι)
    (hf : 0 < f i) :
    flux t (f i) (g i) (r i) (z i)
      (gen S f i) (gen S g i) (gen S r i) (gen S z i) =
    ∑ j, S i j * flux t (f i) (g i) (r i) (z i) (f j) (g j) (r j) (z j) := by
  let F := fun (a : ι → ℝ) => ∑ j, S i j * a j
  calc
    _ = flux t (f i) (g i) (r i) (z i) (F f) (F g) (F r) (F z) := by
        unfold gen flux F
        field_simp [hf.ne']
        ring
    _ = _ := by
        unfold flux F
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring

def cellSum (S : ι → ι → ℝ) (t : ℝ) (f g : ι → ℝ) : ℝ :=
  ∑ i, entropyCell t (f i) (g i) (gen S f i) (gen S (gen S f) i)

def fluxSum (S : ι → ι → ℝ) (t : ℝ) (f g : ι → ℝ) : ℝ :=
  let r := gen S f
  let z := gen S r
  ∑ i, flux t (f i) (g i) (r i) (z i) (r i) (gen S g i) (z i) (gen S z i)

theorem fluxSum_nonpos (S : ι → ι → ℝ) (t : ℝ) (f g : ι → ℝ)
    (hs : ∀ i j, S i j = S j i) (hn : ∀ i j, 0 ≤ S i j)
    (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i)
    (he : ∀ a b : ℝ, 0 < a → 0 < b →
      2*(a-b)^2 ≤ (a+b)*(a-b)*(Real.log a - Real.log b)) :
    fluxSum S t f g ≤ 0 := by
  let r := gen S f
  let z := gen S r
  let K := fun i j => S i j * flux t (f i) (g i) (r i) (z i) (f j) (g j) (r j) (z j)
  have hk : fluxSum S t f g = ∑ i, ∑ j, K i j := by
    unfold fluxSum
    apply Finset.sum_congr rfl
    intro i _
    exact expand_flux S t f g r z i (hf i)
  have hpair (i j) : K i j + K j i ≤ 0 := by
    unfold K
    rw [← hs i j, ← mul_add]
    apply mul_nonpos_of_nonneg_of_nonpos (hn i j)
    exact pair_flux t _ _ _ _ _ _ _ _ (hf i) (hg i) (hf j) (hg j)
      (he _ _ (mul_pos (hg i) (hf j)) (mul_pos (hf i) (hg j)))
  have hv : (∑ i, ∑ j, (K i j + K j i)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => hpair i j
  simp only [Finset.sum_add_distrib] at hv
  have hq : (∑ i, ∑ j, K j i) = ∑ i, ∑ j, K i j := Finset.sum_comm
  linarith only [hv, hq, hk]


def Flow (S : ι → ι → ℝ) (f : ℝ → ι → ℝ) : Prop :=
  ∀ t i, HasDerivAt (fun x => f x i) (gen S (f t) i) t

theorem Flow.apply_gen {S : ι → ι → ℝ} {f : ℝ → ι → ℝ} (hf : Flow S f) :
    Flow S (fun t => gen S (f t)) := by
  intro t i
  exact (HasDerivAt.sum (u := Finset.univ)
    (A := fun j s => S i j * f s j) (A' := fun j => S i j * gen S (f t) j)
    (fun j _ => (hf t j).const_mul (S i j))).sub (hf t i)

theorem cellSum_deriv {S : ι → ι → ℝ} {f g : ℝ → ι → ℝ}
    (hf : Flow S f)
    (hg : ∀ t i, HasDerivAt (fun x => g x i) (-(gen S (g t) i)) t)
    (t : ℝ) (pf : ∀ i, 0 < f t i) (pg : ∀ i, 0 < g t i) :
    HasDerivAt (fun s => cellSum S s (f s) (g s))
      (fluxSum S t (f t) (g t)) t :=
  HasDerivAt.sum (u := Finset.univ)
    (A := fun i s => entropyCell s (f s i) (g s i)
      (gen S (f s) i) (gen S (gen S (f s)) i))
    (A' := fun i => flux t (f t i) (g t i) (gen S (f t) i) (gen S (gen S (f t)) i)
      (gen S (f t) i) (gen S (g t) i) (gen S (gen S (f t)) i)
      (gen S (gen S (gen S (f t))) i))
    (fun i _ => entropyCell_deriv (pf i) (pg i) (hf t i) (hg t i)
      (hf.apply_gen t i) (hf.apply_gen.apply_gen t i))

theorem cellSum_compare {S : ι → ι → ℝ} {f g : ℝ → ι → ℝ} {T : ℝ} (ht : 0 ≤ T)
    (hs : ∀ i j, S i j = S j i) (hn : ∀ i j, 0 ≤ S i j)
    (hf : Flow S f)
    (hg : ∀ t i, HasDerivAt (fun x => g x i) (-(gen S (g t) i)) t)
    (pf : ∀ t ∈ Set.Icc 0 T, ∀ i, 0 < f t i)
    (pg : ∀ t ∈ Set.Icc 0 T, ∀ i, 0 < g t i)
    (he : ∀ a b : ℝ, 0 < a → 0 < b →
      2*(a-b)^2 ≤ (a+b)*(a-b)*(Real.log a - Real.log b)) :
    cellSum S T (f T) (g T) ≤ cellSum S 0 (f 0) (g 0) := by
  have d (t) (h : t ∈ Set.Icc 0 T) :=
    cellSum_deriv hf hg t (pf t h) (pg t h)
  have hmono := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) T)
    (f := fun t => cellSum S t (f t) (g t))
    (f' := fun t => fluxSum S t (f t) (g t))
    (fun t h => (d t h).continuousAt.continuousWithinAt)
    (fun t h => (d t (interior_subset h)).hasDerivWithinAt)
    (fun t h => fluxSum_nonpos S t (f t) (g t) hs hn
      (pf t (interior_subset h)) (pg t (interior_subset h)) he)
  exact hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht


def pairing (f g : ι → ℝ) : ℝ := ∑ i, f i * g i

theorem gen_symmetry {S : ι → ι → ℝ} (hs : ∀ i j, S i j = S j i) (f g : ι → ℝ) :
    pairing (gen S f) g = pairing f (gen S g) := by
  unfold pairing gen
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs j i]
  ring

theorem pairing_const {S : ι → ι → ℝ} {f g : ℝ → ι → ℝ}
    (hs : ∀ i j, S i j = S j i) (hf : Flow S f)
    (hg : ∀ t i, HasDerivAt (fun x => g x i) (-(gen S (g t) i)) t)
    (T : ℝ) : pairing (f 0) (g 0) = pairing (f T) (g T) := by
  have h (t : ℝ) : HasDerivAt (fun s => pairing (f s) (g s)) 0 t := by
    have a := HasDerivAt.sum (u := Finset.univ)
      (A := fun i s => f s i * g s i)
      (A' := fun i => gen S (f t) i * g t i + f t i * (-(gen S (g t) i)))
      (x := t) (fun i _ => (hf t i).mul (hg t i))
    apply a.congr_deriv
    simp only [mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [← sub_eq_add_neg]
    exact sub_eq_zero.mpr (gen_symmetry hs (f t) (g t))
  exact is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt)
    (fun x => (h x).deriv) 0 T

def contrast (f g : ι → ℝ) : ℝ :=
  ∑ i, f i*g i*(Real.log (f i)-Real.log (g i))

theorem contrast_upper {f g : ι → ℝ} {m : ℝ} (pf : ∀ i, 0 < f i)
    (pg : ∀ i, 0 < g i) (hm : 0 < m) (h : pairing f g = m)
    (hn : (∑ i, (f i)^2) ≤ 1) : contrast f g ≤ -m * Real.log m := by
  have aux (i : ι) : f i*g i*(Real.log (f i)-Real.log (g i)) ≤
      m*(f i)^2 - f i*g i - f i*g i*Real.log m := by
    have hf := pf i
    have hg := pg i
    have hp : 0 < m*f i/g i := by positivity
    have hlog := Real.log_le_sub_one_of_pos hp
    rw [Real.log_div (mul_pos hm hf).ne' hg.ne', Real.log_mul hm.ne' hf.ne'] at hlog
    have h1 := mul_le_mul_of_nonneg_left hlog (mul_pos hf hg).le
    have eq : f i*g i*(m*f i/g i-1) = m*(f i)^2 - f i*g i := by
      field_simp
      ring
    rw [eq] at h1
    linarith only [h1]
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => aux i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul] at s
  unfold pairing at h
  rw [h] at s
  unfold contrast
  linarith only [s, mul_le_mul_of_nonneg_left hn hm.le]

theorem contrast_lower {f g : ι → ℝ} {m : ℝ} (pf : ∀ i, 0 < f i)
    (pg : ∀ i, 0 < g i) (hm : 0 < m) (h : pairing f g = m)
    (hn : (∑ i, (g i)^2) ≤ 1) : m * Real.log m ≤ contrast f g := by
  have h' : pairing g f = m := by
    rw [← h]
    unfold pairing
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have e : contrast g f = -contrast f g := by
    unfold contrast
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith only [contrast_upper pg pf hm h' hn, e]


theorem quadratic_sum (f g r : ι → ℝ) (pf : ∀ i, 0 < f i) (pg : ∀ i, 0 < g i)
    {m b : ℝ} (hm : 0 < m) (h : pairing f g = m) (hb : pairing r g = b) :
    b^2/m ≤ ∑ i, g i * ((r i)^2/f i) := by
  have hlocal (i : ι) :
      (2*(b/m)) * (r i*g i) - (b/m)^2 * (f i*g i) ≤ g i * ((r i)^2/f i) := by
    have p := pf i
    have q := mul_nonneg (pg i).le (sq_nonneg (r i-(b/m)*f i))
    apply le_of_mul_le_mul_left _ p
    rw [show f i * (g i * ((r i)^2/f i)) = g i*(r i)^2 by field_simp]
    linarith only [q]
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlocal i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at s
  unfold pairing at h hb
  rw [hb, h] at s
  apply le_trans _ s
  apply le_of_eq
  field_simp
  ring

theorem cell_decompose (S : ι → ι → ℝ) (t : ℝ) (f g : ι → ℝ) :
    cellSum S t f g = contrast f g +
      2*t^2*((∑ i, g i * ((gen S f i)^2/f i)) - pairing (gen S (gen S f)) g) -
      2*t*pairing (gen S f) g := by
  unfold cellSum entropyCell contrast pairing
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    mul_sub]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem log_curvature {S : ι → ι → ℝ} {u v f g : ι → ℝ} {t m b c : ℝ}
    (pu : ∀ i, 0 < u i) (pv : ∀ i, 0 < v i)
    (pf : ∀ i, 0 < f i) (pg : ∀ i, 0 < g i)
    (nu : (∑ i, (u i)^2) ≤ 1) (ng : (∑ i, (g i)^2) ≤ 1)
    (hm : 0 < m) (h0 : pairing u v = m) (h : pairing f g = m)
    (hb : pairing (gen S f) g = b) (hc : pairing (gen S (gen S f)) g = c)
    (hD : cellSum S t f g ≤ cellSum S 0 u v) :
    Real.log m ≤ t*(b/m) + t^2*((c*m-b*b)/m^2) := by
  rw [cell_decompose, cell_decompose, hb, hc] at hD
  have hu := contrast_upper pu pv hm h0 nu
  have hl := contrast_lower pf pg hm h ng
  have hq := mul_le_mul_of_nonneg_left
    (quadratic_sum f g (gen S f) pf pg hm h hb) (sq_nonneg t)
  apply le_of_mul_le_mul_left _ hm
  rw [show m * (t*(b/m) + t^2*((c*m-b*b)/m^2)) =
       t*b+t^2*(c-b^2/m) by field_simp; ring]
  linarith only [hD, hu, hl, hq]


theorem flow_bound {S : ι → ι → ℝ} (hs : ∀ i j, S i j = S j i)
    (hn : ∀ i j, 0 ≤ S i j) (hr : ∀ i, ∑ j, S i j ≤ 1)
    (u : ι → ℝ) : pairing (gen S u) u ≤ 0 := by
  let K := fun i j => S i j * u j * u i
  have haux (i j : ι) : K i j + K j i ≤
      S i j * (u i)^2 + S j i * (u j)^2 := by
    unfold K
    rw [← hs i j]
    linarith only [mul_nonneg (hn i j) (sq_nonneg (u i-u j))]
  have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => haux i j
  simp only [Finset.sum_add_distrib] at h1
  have h2 : (∑ i, ∑ j, K j i) = ∑ i, ∑ j, K i j := Finset.sum_comm
  have h3 : (∑ i, ∑ j, S j i * (u j)^2) = ∑ i, ∑ j, S i j * (u i)^2 := Finset.sum_comm
  have h4 : (∑ i, ∑ j, S i j * (u i)^2) ≤ ∑ i, u i * u i := by
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_mul]
    simpa only [one_mul, sq] using mul_le_mul_of_nonneg_right (hr i) (sq_nonneg (u i))
  change (∑ i, ((∑ j, S i j * u j)-u i)*u i) ≤ 0
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  change (∑ i, ∑ j, K i j) - _ ≤ 0
  linarith only [h1, h2, h3, h4]

theorem flow_contraction {S : ι → ι → ℝ} {f : ℝ → ι → ℝ}
    (hs : ∀ i j, S i j = S j i) (hn : ∀ i j, 0 ≤ S i j)
    (hr : ∀ i, ∑ j, S i j ≤ 1) (hf : Flow S f)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑ i, (f t i)^2) ≤ ∑ i, (f 0 i)^2 := by
  have hd (s : ℝ) : HasDerivAt (fun a => ∑ i, (f a i)^2)
      (2*pairing (gen S (f s)) (f s)) s := by
    apply (HasDerivAt.sum (u := Finset.univ)
      (A := fun i a => (f a i)^2)
      (A' := fun i => (2:ℕ) * (f s i)^(2-1:ℕ) * gen S (f s) i)
      (x := s) (fun i _ => (hf s i).pow 2)).congr_deriv
    unfold pairing
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    norm_num
    ring
  have hmono := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) t)
    (f := fun a => ∑ i, (f a i)^2) (f' := fun s => 2*pairing (gen S (f s)) (f s))
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).hasDerivWithinAt)
    (fun s _ => mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (flow_bound hs hn hr (f s)))
  exact hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht


/-- The measurement and its first two derivatives are written without division. -/
def value (f : ℝ → ι → ℝ) (v : ι → ℝ) (t : ℝ) : ℝ := pairing (f t) v
def first (S : ι → ι → ℝ) (f : ℝ → ι → ℝ) (v : ι → ℝ) (t : ℝ) : ℝ :=
  pairing (gen S (f t)) v
def second (S : ι → ι → ℝ) (f : ℝ → ι → ℝ) (v : ι → ℝ) (t : ℝ) : ℝ :=
  pairing (gen S (gen S (f t))) v

theorem value_deriv {S : ι → ι → ℝ} {f : ℝ → ι → ℝ}
    (hf : Flow S f) (v : ι → ℝ) (t : ℝ) :
    HasDerivAt (value f v) (first S f v t) t :=
  HasDerivAt.sum (u := Finset.univ) (A := fun i s => f s i * v i)
    (A' := fun i => gen S (f t) i * v i) (fun i _ => (hf t i).mul_const (v i))

theorem first_deriv {S : ι → ι → ℝ} {f : ℝ → ι → ℝ}
    (hf : Flow S f) (v : ι → ℝ) (t : ℝ) :
    HasDerivAt (first S f v) (second S f v t) t :=
  value_deriv hf.apply_gen v t

theorem flow_curvature {S : ι → ι → ℝ} {f g : ℝ → ι → ℝ}
    (hs : ∀ i j, S i j = S j i) (hn : ∀ i j, 0 ≤ S i j)
    (hf : Flow S f) (hg : Flow S g)
    (pf : ∀ t : ℝ, 0 ≤ t → ∀ i, 0 < f t i)
    (pg : ∀ t : ℝ, 0 ≤ t → ∀ i, 0 < g t i)
    (nf : (∑ i, (f 0 i)^2) ≤ 1) (ng : (∑ i, (g 0 i)^2) ≤ 1)
    (t : ℝ) (ht : 0 < t) (hm : 0 < value f (g 0) t) :
    Real.log (value f (g 0) t) ≤ t*(first S f (g 0) t/value f (g 0) t) +
      t^2*((second S f (g 0) t*value f (g 0) t - first S f (g 0) t*first S f (g 0) t) /
        value f (g 0) t^2) := by
  let b := fun s => g (t-s)
  have hb (s i) : HasDerivAt (fun x => b x i) (-(gen S (b s) i)) s := by
    have d := (hg (t-s) i).comp s ((hasDerivAt_id' s).const_sub t)
    apply d.congr_deriv
    simp [b]
  have hb₀ : b t = g 0 := by simp [b]
  have hp (s) (h : s ∈ Set.Icc 0 t) := pg (t-s) (sub_nonneg.mpr h.2)
  have hD := cellSum_compare ht.le hs hn hf hb (fun s h => pf s h.1) hp
    (fun _ _ ha hc => log_jump ha hc)
  have h0 := pairing_const hs hf hb t
  rw [hb₀] at hD h0
  exact log_curvature (pf 0 le_rfl) (hp 0 (Set.left_mem_Icc.mpr ht.le))
    (pf t ht.le) (pg 0 le_rfl) nf ng hm h0 rfl rfl rfl hD

theorem positive_case [Nonempty ι] {S : ι → ι → ℝ} {f g : ℝ → ι → ℝ}
    (hs : ∀ i j, S i j = S j i) (hn : ∀ i j, 0 ≤ S i j)
    (hr : ∀ i, ∑ j, S i j ≤ 1) (hf : Flow S f) (hg : Flow S g)
    (pf : ∀ t : ℝ, 0 ≤ t → ∀ i, 0 < f t i)
    (pg : ∀ t : ℝ, 0 ≤ t → ∀ i, 0 < g t i)
    (nf : (∑ i, (f 0 i)^2) ≤ 1) (ng : (∑ i, (g 0 i)^2) ≤ 1)
    (t : ℝ) (ht : 0 < t) :
    2*Real.log (value f (g 0) t) ≤
      t^2*((second S f (g 0) t*value f (g 0) t - first S f (g 0) t*first S f (g 0) t) /
        value f (g 0) t^2) := by
  have pos (s : ℝ) (h : 0 < s) : 0 < value f (g 0) s :=
    Finset.sum_pos (fun i _ => mul_pos (pf s h.le i) (pg 0 le_rfl i))
      Finset.univ_nonempty
  have sign (s : ℝ) (h : 0 < s) : Real.log (value f (g 0) s) ≤ 0 := by
    have h1 := (flow_contraction hs hn hr hf h.le).trans nf
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (f s) (g 0)
    have h3 := mul_le_mul h1 ng (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) zero_le_one
    have h4 : value f (g 0) s ^ 2 ≤ 1 * 1 := h2.trans h3
    exact Real.log_nonpos (pos s h).le (by nlinarith only [h4])
  exact slope (fun s h => (value_deriv hf (g 0) s).log (pos s h).ne')
    (fun s h => (first_deriv hf (g 0) s).div (value_deriv hf (g 0) s) (pos s h).ne')
    sign (fun s h => flow_curvature hs hn hf hg pf pg nf ng s h (pos s h)) t ht


def blend (f b : ℝ → ι → ℝ) (a : ℝ) (s : ℝ) (i : ι) : ℝ :=
  (1-a)*f s i + a*b s i

theorem flow_blend {S : ι → ι → ℝ} {f b : ℝ → ι → ℝ}
    (hf : Flow S f) (hb : Flow S b) (a : ℝ) : Flow S (blend f b a) := by
  intro t i
  apply (((hf t i).const_mul (1-a)).add ((hb t i).const_mul a)).congr_deriv
  unfold gen blend
  simp only [mul_add, Finset.sum_add_distrib, mul_sub, Finset.mul_sum]
  have e (c : ℝ) (v : ι → ℝ) :
      (∑ j, c * (S i j * v j)) = ∑ j, S i j * (c * v j) := by
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e _ (f t), e _ (b t)]
  ring

theorem blend_bound {f b : ℝ → ι → ℝ} {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (nf : (∑ i, (f 0 i)^2) ≤ 1) (nb : (∑ i, (b 0 i)^2) ≤ 1) :
    (∑ i, (blend f b a 0 i)^2) ≤ 1 := by
  have h0 := sub_nonneg.mpr ha.2.le
  have h1 := ha.1.le
  calc
    _ ≤ ∑ i, ((1-a)*(f 0 i)^2 + a*(b 0 i)^2) := by
        apply Finset.sum_le_sum
        intro i _
        unfold blend
        linarith only [mul_nonneg (mul_nonneg h0 h1) (sq_nonneg (f 0 i-b 0 i))]
    _ ≤ 1 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        linarith only [mul_le_mul_of_nonneg_left nf h0, mul_le_mul_of_nonneg_left nb h1]

theorem measure_limit {m p q : ℝ → ℝ} (t : ℝ) (hm : 0 < m 0)
    (cm : Continuous m) (cp : Continuous p) (cq : Continuous q)
    (hi : ∀ a ∈ Set.Ioo (0:ℝ) 1,
      2*Real.log (m a) ≤ t^2*((q a*m a - p a*p a)/m a^2)) :
    2*Real.log (m 0) ≤ t^2*((q 0*m 0 - p 0*p 0)/m 0^2) := by
  have c1 : ContinuousAt (fun a => 2*Real.log (m a)) 0 :=
    continuousAt_const.mul (cm.continuousAt.log hm.ne')
  have c2 : ContinuousAt (fun a => t^2*((q a*m a-p a*p a)/m a^2)) 0 :=
    continuousAt_const.mul (((cq.mul cm).sub (cp.mul cp)).continuousAt.div
      (cm.pow 2).continuousAt (pow_ne_zero 2 hm.ne'))
  apply le_of_tendsto_of_tendsto
    (c1.continuousWithinAt (s := Set.Ioi 0))
    (c2.continuousWithinAt (s := Set.Ioi 0))
  exact Filter.Eventually.mono (Filter.eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1))) hi

theorem nonnegative_case [Nonempty ι] {S : ι → ι → ℝ} {f g b : ℝ → ι → ℝ}
    (hs : ∀ i j, S i j = S j i) (hn : ∀ i j, 0 ≤ S i j)
    (hr : ∀ i, ∑ j, S i j ≤ 1) (hf : Flow S f) (hg : Flow S g) (hb : Flow S b)
    (pf : ∀ t : ℝ, 0 ≤ t → ∀ i, 0 ≤ f t i)
    (pg : ∀ t : ℝ, 0 ≤ t → ∀ i, 0 ≤ g t i)
    (pb : ∀ t : ℝ, 0 ≤ t → ∀ i, 0 < b t i)
    (nf : (∑ i, (f 0 i)^2) ≤ 1) (ng : (∑ i, (g 0 i)^2) ≤ 1)
    (nb : (∑ i, (b 0 i)^2) ≤ 1)
    (t : ℝ) (ht : 0 < t) (h : 0 < value f (g 0) t) :
    2*Real.log (value f (g 0) t) ≤
      t^2*((second S f (g 0) t*value f (g 0) t - first S f (g 0) t*first S f (g 0) t) /
        value f (g 0) t^2) := by
  have h0 : blend f b 0 = f := by funext s i; simp [blend]
  have h1 : blend g b 0 = g := by funext s i; simp [blend]
  have hc (w : ℝ → ι → ℝ) (s : ℝ) (i : ι) :
      Continuous (fun a => blend w b a s i) :=
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hj (w : ℝ → ι → ℝ) (hw : ∀ i, Continuous fun a => w a i) (i : ι) :
      Continuous (fun a => gen S (w a) i) :=
    (continuous_finset_sum _ (fun j _ => continuous_const.mul (hw j))).sub (hw i)
  let w := fun a => blend f b a t
  have hw (i) := hc f t i
  have hG (i) := hc g 0 i
  have hJ (i) := hj w hw i
  have hK (i) := hj (fun a => gen S (w a)) hJ i
  have hi : 2*Real.log (value (blend f b 0) (blend g b 0 0) t) ≤
      t^2*((second S (blend f b 0) (blend g b 0 0) t*value (blend f b 0) (blend g b 0 0) t
       - first S (blend f b 0) (blend g b 0 0) t*first S (blend f b 0) (blend g b 0 0) t) /
         value (blend f b 0) (blend g b 0 0) t^2) := by
    apply measure_limit (m := fun a => value (blend f b a) (blend g b a 0) t)
      (p := fun a => first S (blend f b a) (blend g b a 0) t)
      (q := fun a => second S (blend f b a) (blend g b a 0) t) t
    · simpa only [h0,h1] using h
    · exact continuous_finset_sum _ (fun i _ => (hw i).mul (hG i))
    · exact continuous_finset_sum _ (fun i _ => (hJ i).mul (hG i))
    · exact continuous_finset_sum _ (fun i _ => (hK i).mul (hG i))
    · intro a ha
      have hp (u : ℝ → ι → ℝ) (hu : ∀ s : ℝ, 0 ≤ s → ∀ i, 0 ≤ u s i)
          (s) (hs' : 0 ≤ s) (i) : 0 < blend u b a s i :=
        add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ha.2.le)
          (hu s hs' i)) (mul_pos ha.1 (pb s hs' i))
      exact positive_case hs hn hr (flow_blend hf hb a) (flow_blend hg hb a)
        (hp f pf) (hp g pg) (blend_bound ha nf nb) (blend_bound ha ng nb) t ht
  simpa only [h0,h1] using hi


theorem log_second {S : ι → ι → ℝ} {f : ℝ → ι → ℝ}
    (hf : Flow S f) (v : ι → ℝ) (t : ℝ) (h : 0 < value f v t) :
    HasDerivAt (deriv (fun s => Real.log (value f v s)))
      ((second S f v t * value f v t - first S f v t * first S f v t) /
        value f v t ^ 2) t := by
  have hder := (first_deriv hf v t).div (value_deriv hf v t) h.ne'
  apply hder.congr_of_eventuallyEq
  have ha := (value_deriv hf v t).continuousAt.eventually_ne h.ne'
  exact ha.mono fun s hs => ((value_deriv hf v s).log hs).deriv

/-- Conjecture 6.1 of M. Sağlam, arXiv:1808.06717, on its logarithmic
domain. The actual finite heat measurement is used and differentiated.
The norms can be less than one. No strict positivity of either vector
and no irreducibility of the symmetric substochastic matrix are assumed. -/
theorem saglam [Nonempty ι] (S : ι → ι → ℝ) (u v : ι → ℝ)
    (hs : ∀ i j, S i j = S j i) (hn : ∀ i j, 0 ≤ S i j)
    (hr : ∀ i, ∑ j, S i j ≤ 1)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (nu : (∑ i, (u i)^2) ≤ 1) (nv : (∑ i, (v i)^2) ≤ 1)
    (t : ℝ) (ht : 0 < t) (hm : 0 < ∑ i, heat S u t i * v i) :
    2*Real.log (∑ i, heat S u t i * v i) ≤
      t^2*deriv (deriv (fun s => Real.log (∑ i, heat S u s i * v i))) t := by
  let c : ι → ℝ := fun _ => 1/((Fintype.card ι : ℝ)+1)
  have hc (i) : 0 < c i := by unfold c; positivity
  have nc : (∑ i, (c i)^2) ≤ 1 := by
    simp only [c, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [show 0 ≤ (Fintype.card ι : ℝ) by positivity]
  have f (w : ι → ℝ) : Flow S (heat S w) := heat_deriv S w
  have q (w : ι → ℝ) : heat S w 0 = w := funext (heat_zero S w)
  have h' := nonnegative_case hs hn hr (f u) (f v) (f c)
    (fun _ ht' => heat_nonneg hn hu ht') (fun _ ht' => heat_nonneg hn hv ht')
    (fun _ ht' => heat_pos hn hc ht') (by rw [q]; exact nu)
    (by rw [q]; exact nv) (by rw [q]; exact nc) t ht (by rw [q]; exact hm)
  rw [q v] at h'
  change 2*Real.log (value (heat S u) v t) ≤
    t^2*deriv (deriv (fun s => Real.log (value (heat S u) v s))) t
  rw [(log_second (f u) v t hm).deriv]
  exact h'

#print axioms matOp_apply
#print axioms heat_zero
#print axioms heat_add
#print axioms heat_smul
#print axioms heat_linear
#print axioms heat_lower
#print axioms heat_nonneg
#print axioms heat_pos
#print axioms heat_deriv
#print axioms slope
#print axioms log_jump
#print axioms edge_nonpos
#print axioms pair_flux
#print axioms entropyCell_deriv
#print axioms expand_flux
#print axioms fluxSum_nonpos
#print axioms Flow.apply_gen
#print axioms cellSum_deriv
#print axioms cellSum_compare
#print axioms gen_symmetry
#print axioms pairing_const
#print axioms contrast_upper
#print axioms contrast_lower
#print axioms quadratic_sum
#print axioms cell_decompose
#print axioms log_curvature
#print axioms flow_bound
#print axioms flow_contraction
#print axioms value_deriv
#print axioms first_deriv
#print axioms flow_curvature
#print axioms positive_case
#print axioms flow_blend
#print axioms blend_bound
#print axioms measure_limit
#print axioms nonnegative_case
#print axioms log_second
#print axioms saglam

end MeasuredHeat

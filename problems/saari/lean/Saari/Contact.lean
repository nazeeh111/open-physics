import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Why a finite list of exact derivatives suffices

The ideal argument selects a common finite cutoff, independently of the
trajectory. A differential inequality propagates an initially vanishing
finite list on an interval, without assuming analyticity.
-/

noncomputable section
open MvPolynomial Finset Set

namespace Saari.Contact

variable {σ : Type*}

abbrev Poly (σ : Type*) := MvPolynomial σ ℝ

/-- Polynomial equations along one real trajectory. Constants can be state
coordinates with zero derivative, so the cutoff can be uniform in parameters. -/
def Follows (F : σ → Poly σ) (S : Set ℝ) (x : ℝ → σ → ℝ) : Prop :=
  ∀ t ∈ S, ∀ i, HasDerivWithinAt (fun u => x u i) (eval (x t) (F i)) S t

/-- The derivative of a polynomial along a polynomial vector field is polynomial. -/
theorem derivative_exists (F : σ → Poly σ) (p : Poly σ) :
    ∃ d : Poly σ, ∀ (S : Set ℝ) (x : ℝ → σ → ℝ), Follows F S x →
      ∀ t ∈ S, HasDerivWithinAt (fun u => eval (x u) p) (eval (x t) d) S t := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun S x _ t _ => ?_⟩
    simpa only [eval_C, map_zero] using hasDerivWithinAt_const t S a
  | add p q ih jh =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨e,he⟩ := jh
    refine ⟨d+e, fun S x hs t ht => ?_⟩
    simpa only [map_add] using (hd S x hs t ht).add (he S x hs t ht)
  | mul_X p i ih =>
    obtain ⟨d,hd⟩ := ih
    refine ⟨d * X i + p * F i, fun S x hs t ht => ?_⟩
    simpa only [map_add, map_mul, eval_X] using (hd S x hs t ht).mul (hs t ht i)

def along (F : σ → Poly σ) (p : Poly σ) : Poly σ :=
  Classical.choose (derivative_exists F p)

def jet (F : σ → Poly σ) (p : Poly σ) : ℕ → Poly σ
  | 0 => p
  | n+1 => along F (jet F p n)

variable {F : σ → Poly σ} {S : Set ℝ} {x : ℝ → σ → ℝ} {t u : ℝ}

theorem Follows.deriv (hs : Follows F S x) (p : Poly σ) (ht : t ∈ S) :
    HasDerivWithinAt (fun r => eval (x r) p) (eval (x t) (along F p)) S t :=
  Classical.choose_spec (derivative_exists F p) S x hs t ht

theorem Follows.jet_deriv (hs : Follows F S x) (p : Poly σ) (n : ℕ) (ht : t ∈ S) :
    HasDerivWithinAt (fun r => eval (x r) (jet F p n))
      (eval (x t) (jet F p (n+1))) S t := hs.deriv _ ht

variable [Finite σ]

/-- One polynomial matrix closes the whole list of derivatives. -/
theorem finite_relations (p : ℕ → Poly σ) :
    ∃ n : ℕ, ∃ c : Fin (n+1) → Fin (n+1) → Poly σ,
      ∀ i, ∑ j, c i j * p j.val = p (i.val+1) := by
  let I : ℕ →o Ideal (Poly σ) :=
    ⟨fun k => Ideal.span (Set.range (fun i : Fin (k+1) => p i.val)), by
      intro i j hij
      apply Ideal.span_mono
      rintro _ ⟨a, rfl⟩
      exact ⟨⟨a.val, lt_of_lt_of_le a.isLt (Nat.add_le_add_right hij 1)⟩, rfl⟩⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (isNoetherianRing_iff.mp (inferInstance : IsNoetherianRing (MvPolynomial σ ℝ))) I
  have h (i : Fin (n+1)) : p (i.val+1) ∈ I n := by
    rw [hn (n+1) (Nat.le_succ n)]
    exact Ideal.subset_span (show p (i.val+1) ∈ Set.range (fun j : Fin (n+1+1) => p j.val)
      from ⟨⟨i.val+1, Nat.succ_lt_succ i.isLt⟩,rfl⟩)
  have he (i : Fin (n+1)) : ∃ b : Fin (n+1) → Poly σ, ∑ j, b j * p j.val = p (i.val+1) :=
    Ideal.mem_span_range_iff_exists_fun.mp (h i)
  exact ⟨n, fun i => Classical.choose (he i), fun i => Classical.choose_spec (he i)⟩

private theorem propagate {f d : ℝ → ℝ} {C : ℝ} (hs : Convex ℝ S)
    (hd : ∀ r ∈ S, HasDerivWithinAt f (d r) S r)
    (hb : ∀ r ∈ S, |d r| ≤ C * f r)
    (hp : ∀ r ∈ S, 0 ≤ f r) (ht : t ∈ S) (hu : u ∈ S) (hz : f t = 0) :
    f u = 0 := by
  have he (c r : ℝ) (hr : r ∈ S) :
      HasDerivWithinAt (fun w => f w * Real.exp (c*w))
        ((d r + c*f r) * Real.exp (c*r)) S r := by
    refine ((hd r hr).mul ((hasDerivWithinAt_id r S).const_mul c).exp).congr_deriv ?_
    simp only [id_eq]
    ring
  have hc (c : ℝ) : ContinuousOn (fun w => f w * Real.exp (c*w)) S :=
    fun r hr => (he c r hr).continuousWithinAt
  have haux (c : ℝ) (h : f u * Real.exp (c*u) ≤ f t * Real.exp (c*t)) : f u = 0 := by
    rw [hz, zero_mul] at h
    exact le_antisymm (nonpos_of_mul_nonpos_left h (Real.exp_pos _)) (hp u hu)
  rcases le_total t u with h|h
  · apply haux (-C)
    have ha := antitoneOn_of_hasDerivWithinAt_nonpos hs (hc (-C))
      (f' := fun r => (d r + -C*f r) * Real.exp (-C*r))
      (fun r hr => (he (-C) r (interior_subset hr)).mono interior_subset)
      (fun r hr => mul_nonpos_of_nonpos_of_nonneg
        (by linarith only [(abs_le.mp (hb r (interior_subset hr))).2]) (Real.exp_pos _).le)
    exact ha ht hu h
  · apply haux C
    have ha := monotoneOn_of_hasDerivWithinAt_nonneg hs (hc C)
      (f' := fun r => (d r + C*f r) * Real.exp (C*r))
      (fun r hr => (he C r (interior_subset hr)).mono interior_subset)
      (fun r hr => mul_nonneg
        (by linarith only [(abs_le.mp (hb r (interior_subset hr))).1]) (Real.exp_pos _).le)
    exact ha hu ht h

/-- Finite polynomial criteria propagate on the original interval. -/
theorem finite_test (F : σ → Poly σ) (p : Poly σ) :
    ∃ n : ℕ, ∀ (S : Set ℝ) (x : ℝ → σ → ℝ), Follows F S x → Convex ℝ S →
      ∀ t ∈ S, (∀ i ≤ n, eval (x t) (jet F p i) = 0) →
        ∀ u ∈ S, eval (x u) p = 0 := by
  obtain ⟨n,c,he⟩ := finite_relations (jet F p)
  refine ⟨n, fun S x hx hs t ht hz u hu => ?_⟩
  let y (i : Fin (n+1)) (r : ℝ) := eval (x r) (jet F p i.val)
  let f (r : ℝ) := ∑ i, (y i r)^2
  let a (i j : Fin (n+1)) (r : ℝ) := eval (x r) (c i j)
  let b (r : ℝ) := ∑ i, ∑ j, 2 * |a i j r|
  let D := Set.uIcc t u
  have hsub : D ⊆ S := by
    rw [show D = Set.uIcc t u from rfl, ← segment_eq_uIcc]
    exact hs.segment_subset ht hu
  have hb : ContinuousOn b D := by
    apply continuousOn_finset_sum
    intro i _
    apply continuousOn_finset_sum
    intro j _
    have hcon : ContinuousOn (a i j) D := fun r hr =>
      (hx.deriv (c i j) (hsub hr)).continuousWithinAt.mono hsub
    exact continuousOn_const.mul hcon.abs
  obtain ⟨C,hC⟩ := (isCompact_uIcc.image_of_continuousOn hb).bddAbove
  have hp (r : ℝ) (_ : r ∈ D) : 0 ≤ f r := sum_nonneg fun i _ => sq_nonneg _
  have hle (r : ℝ) (i : Fin (n+1)) : (y i r)^2 ≤ f r :=
    single_le_sum (f := fun j => (y j r)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  let d (r : ℝ) := ∑ i, ∑ j, 2 * y i r * (a i j r * y j r)
  have hd (r : ℝ) (hr : r ∈ D) : HasDerivWithinAt f (d r) D r := by
    apply HasDerivWithinAt.sum (A := fun i r => (y i r)^2)
    intro i _
    have h := congrArg (eval (x r)) (he i)
    simp only [map_sum, map_mul] at h
    refine (((hx.jet_deriv p i.val (hsub hr)).mono hsub).pow 2).congr_deriv ?_
    rw [← h, mul_sum]
    simp only [a,y,Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hbound (r : ℝ) (hr : r ∈ D) : |d r| ≤ C*f r := by
    have h1 : b r ≤ C := hC (show b r ∈ b '' D from ⟨r,hr,rfl⟩)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (hp r hr))
    unfold b d
    rw [sum_mul]
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i _ => ?_)
    rw [sum_mul]
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun j _ => ?_)
    have h2 : |y i r| * |y j r| ≤ f r := by
      nlinarith only [sq_nonneg (|y i r| - |y j r|), sq_abs (y i r), sq_abs (y j r), hle r i, hle r j]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    convert mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * |a i j r| from
      mul_nonneg (by norm_num) (abs_nonneg _)) using 1
    ring
  have ht' : t ∈ D := left_mem_uIcc
  have hu' : u ∈ D := right_mem_uIcc
  have h0 : f t = 0 := sum_eq_zero fun i _ => by
    simp [y, hz i.val (Nat.le_of_lt_succ i.isLt)]
  have hf := propagate (convex_uIcc t u) hd hbound hp ht' hu' h0
  have hn := hle u ⟨0,Nat.succ_pos n⟩
  rw [hf] at hn
  exact (sq_nonpos_iff _).mp hn

end Saari.Contact

import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Hilbert-space and compactness steps of "Odd observables and zero-entropy
factors in reflection-positive towers". Conditional information and
entropy estimates and the probability laws remain analytic inputs.
-/

noncomputable section
namespace PinskerTower
open Filter
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The copy construction gives the preservation hypothesis. -/
theorem projection_commutes (P Q : E → E)
    (hP : ∀ x y, ⟪P x,y⟫ = ⟪x,P y⟫)
    (hQ : ∀ x y, ⟪Q x,y⟫ = ⟪x,Q y⟫)
    (hpres : ∀ x, Q (P (Q x)) = P (Q x)) :
    Function.Commute P Q := by
  intro x
  apply ext_inner_right ℝ
  intro z
  calc
    ⟪P (Q x),z⟫ = ⟪Q (P (Q x)),z⟫ := by rw [hpres]
    _ = ⟪P (Q x),Q z⟫ := hQ _ _
    _ = ⟪Q x,P (Q z)⟫ := hP _ _
    _ = ⟪x,P (Q z)⟫ := by rw [hQ, hpres]
    _ = ⟪Q (P x),z⟫ := by rw [hQ, hP]


/-- The residual lies in the exterior together with the coarse observation. -/
theorem residual (R Q : E → E)
    (hR : ∀ x y, ⟪R x,y⟫ = ⟪x,R y⟫)
    (hQ : ∀ x y, ⟪Q x,y⟫ = ⟪x,Q y⟫)
    (u : E) (hid : Q (Q u) = Q u) (hread : R (Q u) = Q u) :
    ‖Q u‖ ≤ ‖R u‖ := by
  by_cases h : Q u = 0
  · rw [h, norm_zero]
    exact norm_nonneg _
  have identity : ‖Q u‖ ^ 2 = ⟪Q u, R u⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← hR, hread, ← hQ, hid]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h)
  rw [← sq, identity]
  exact real_inner_le_norm _ _

omit [InnerProductSpace ℝ E] in
/-- The coarser local mark is conditioned forward before translating it. -/
theorem forward (P Q : E → E)
    (hP : ∀ x y, ‖P x - P y‖ ≤ ‖x - y‖)
    (hQ : ∀ x y, ‖Q x - Q y‖ ≤ ‖x - y‖)
    (hpq : Function.Commute P Q) (x y f : E) (hx : P (Q x) = Q x) :
    ‖Q x - Q (P f)‖ ≤ ‖Q x - Q y‖ + ‖y - f‖ := by
  calc
    _ = ‖P (Q x) - P (Q f)‖ := by rw [hx, hpq f]
    _ ≤ ‖Q x - Q f‖ := hP _ _
    _ ≤ ‖Q x - Q y‖ + ‖Q y - Q f‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add le_rfl (hQ y f)


/-- An array with relatively compact range and asymptotically nonpositive
pairings between distinct columns cannot carry a positive nondecreasing
row norm. Columns represent fixed distinct times, starting from an arbitrary
row with the correct norm until those times lie in the time grid. -/
theorem vanishing (B : ℕ → E) (x : ℕ → ℕ → E)
    (hmono : Monotone (fun j => ‖B j‖))
    (hnorm : ∀ j i, ‖x j i‖ = ‖B j‖)
    (hcompact : TotallyBounded (Set.range fun p : ℕ × ℕ => x p.1 p.2))
    (hsign : ∀ i k : ℕ, i ≠ k → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ j in atTop, ⟪x j i, x j k⟫ ≤ ε) :
    ∀ r, B r = 0 := by
  classical
  intro r
  by_contra hr
  let m := ‖B r‖
  have hm : 0 < m := norm_pos_iff.mpr hr
  obtain ⟨s,hs,hcover⟩ := Metric.totallyBounded_iff.mp hcompact (m/3) (by linarith)
  letI := hs.fintype
  let n := Fintype.card s + 1
  have hfin : ∀ᶠ j in atTop, ∀ i k : Fin n, i ≠ k →
      ⟪x j i.val,x j k.val⟫ ≤ m^2/2 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro k
    by_cases he : i = k
    · exact Eventually.of_forall fun _ hk => (hk he).elim
    · have hne : i.val ≠ k.val := fun h => he (Fin.ext h)
      exact (hsign _ _ hne _ (by nlinarith)).mono fun _ h _ => h

  obtain ⟨j,hj,hjk⟩ := ((eventually_ge_atTop r).and hfin).exists
  have near : ∀ i : Fin n, ∃ y : s, dist (x j i.val) y.val < m/3 := by
    intro i
    have hv := hcover (show x j i.val ∈ Set.range
        (fun p : ℕ × ℕ => x p.1 p.2) from ⟨(j,i.val),rfl⟩)
    simp only [Set.mem_iUnion, Metric.mem_ball] at hv
    obtain ⟨y,hy,h⟩ := hv
    exact ⟨⟨y,hy⟩,h⟩
  choose f hf using near
  obtain ⟨i,k,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
      (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  have hi := hf i
  rw [he] at hi
  have close : dist (x j i.val) (x j k.val) < m := by
    have ht := dist_triangle (x j i.val) (f k).val (x j k.val)
    rw [dist_comm (f k).val] at ht
    linarith only [hi,hf k,ht,hm]
  have close2 := pow_lt_pow_left₀ close (dist_nonneg) (show 2 ≠ 0 by decide)
  rw [dist_eq_norm, norm_sub_sq_real, hnorm, hnorm] at close2
  have hb : m ≤ ‖B j‖ := hmono hj
  have hb2 := pow_le_pow_left₀ hm.le hb 2
  linarith only [close2,hb2,hjk i k hn]

#print axioms projection_commutes
#print axioms residual
#print axioms forward
#print axioms vanishing

end PinskerTower

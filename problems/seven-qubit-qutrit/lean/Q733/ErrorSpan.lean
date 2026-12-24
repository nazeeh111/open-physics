import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-! Consequences of lower bounds on the transition energy. The three-copy
certificate inequalities are inputs. The first map collects the identity
coefficients and the second map the nonidentity coefficients. -/
namespace Q733.ErrorSpan
open Module
noncomputable section
set_option maxHeartbeats 650000
variable {E C H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [AddCommGroup C] [Module ℂ C]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

lemma orthogonal_family (K : Submodule ℂ E) {n : ℕ} (hn : n ≤ finrank ℂ K) :
    ∃ x : Fin n → E, Orthonormal ℂ x ∧ ∀ i, x i ∈ K := by
  let b := stdOrthonormalBasis ℂ K
  let j := Fin.castLE hn
  have hi : Function.Injective j := by
    intro i y e
    have d := congrArg Fin.val e
    exact Fin.ext d
  refine ⟨_, (b.orthonormal.comp j hi).comp_linearIsometry K.subtypeₗᵢ, ?_⟩
  exact fun i => (b (j i)).property

theorem bound (v : E →ₗ[ℂ] C) (g : E →ₗ[ℂ] H) {n : ℕ}
    (cost : ∀ x : Fin n → E, Orthonormal ℂ x → (∀ i, v (x i) = 0) →
      0 < ∑ i, ‖g (x i)‖^2) :
    finrank ℂ E < finrank ℂ (LinearMap.range (v.prod g)) + n := by
  have hk : finrank ℂ (LinearMap.ker (v.prod g)) < n := by
    by_contra! h
    obtain ⟨x,hx,hk⟩ := orthogonal_family _ h
    have a (i) : v (x i) = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp (hk i))
    have b (i) : g (x i) = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp (hk i))
    have z := cost x hx a
    simp [b] at z
  rw [← (v.prod g).finrank_range_add_finrank_ker]
  exact Nat.add_lt_add_left hk _

theorem six (v : E →ₗ[ℂ] C) (g : E →ₗ[ℂ] H) (hd : finrank ℂ E = 128)
    (cost : ∀ x : Fin 6 → E, Orthonormal ℂ x → (∀ i, v (x i) = 0) →
      1/12 < (∑ i, ‖g (x i)‖^2)/6) :
    123 ≤ finrank ℂ (LinearMap.range (v.prod g)) := by
  have h := bound v g (n:=6) (fun x hx hv => by linarith only [cost x hx hv])
  omega

theorem full (v : E →ₗ[ℂ] C) (g : E →ₗ[ℂ] H) (hd : finrank ℂ E = 128)
    {a : ℝ} (ha : a ≤ 17/2500)
    (cost : ∀ x : E, ‖x‖ = 1 → v x = 0 → 17/2500 < ‖g x‖^2 + a) :
    128 ≤ finrank ℂ (LinearMap.range (v.prod g)) := by
  have h := bound v g (n:=1) (fun x hx hv => by
    rw [Fin.sum_univ_one]
    linarith only [ha,cost (x 0) (hx.1 0) (hv 0)])
  omega

/-- A comparison for a vector with components of lengths u and w parallel
and perpendicular to the code. Here t is the transition norm on the second
component, and r is the square root of the low-weight mass. -/
lemma positive_bound (u w r t b : ℝ) (hb : 0 < b) (h : b*w^2 ≤ t^2) :
    b*(u^2+w^2) ≤ (1+r^2+b)*(u^2+(t-r*u)^2) := by
  have e : t^2 ≤ (1+r^2)*(u^2+(t-r*u)^2) := by
    linarith only [sq_nonneg ((1+r^2)*u-r*t)]
  linarith only [e,h,mul_nonneg hb.le (sq_nonneg (t-r*u))]

end
end Q733.ErrorSpan

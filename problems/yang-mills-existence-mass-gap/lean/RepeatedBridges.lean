import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Finite implications for the article "Information at a spatial boundary
of a Wilson cylinder". Information identities, the transfer comparison
and the regulator hypotheses are mathematical inputs. All entropy
quantities use natural logarithms.
-/
namespace RepeatedBridges

/-- The subtraction of the common conditioning information cancels
the entire leading trace term in the extension cost. -/
theorem extension_cost (m lam longer first second common tc cost δ : ℝ)
    (hm : 1 ≤ m) (h₁ : lam ≤ second) (h₂ : first ≤ lam + 3 * δ)
    (h₃ : first ≤ common) (h₄ : longer ≤ lam)
    (hid : tc = m * first - common)
    (hc : cost = tc - m/2 * (second + lam) + longer) :
    cost ≤ 3*(m-1)*δ := by
  have hp : 0 ≤ m := by linarith only [hm]
  have hq : 0 ≤ m-1 := by linarith only [hm]
  linarith only [hid, hc, h₃, h₄, mul_le_mul_of_nonneg_left h₁ hp,
    mul_le_mul_of_nonneg_left h₂ hq]

/-- Counting the pair information once on each new strip prevents
reuse of the common variable from incurring a linear entropy cost. -/
theorem common_information (m lam first second common tc δ : ℝ)
    (hm : 1 ≤ m) (h₁ : lam ≤ second) (h₂ : first ≤ lam + 3 * δ)
    (hid : tc = m * first - common)
    (hpair : (m-1)*second ≤ tc) :
    common ≤ lam + 3*m*δ := by
  have hp : 0 ≤ m := by linarith only [hm]
  linarith only [hid, hpair, mul_le_mul_of_nonneg_left h₂ hp,
    mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hm)]

/-- The factor k comes from k alternating copies. The assumption
on their sum is the total correlation chain rule with a nonnegative
conditional total correlation discarded. -/
theorem alternating_copies {ι : Type} [Fintype ι] (r : ι → ℝ)
    (single common tc loss : ℝ)
    (hx : ∀ i, single ≤ r i + loss)
    (hjoint : ∑ i, r i ≤ tc + common) :
    (Fintype.card ι : ℝ) * single ≤ tc + common + Fintype.card ι * loss := by
  have total : ∑ _i : ι, single ≤ ∑ i, (r i + loss) :=
    Finset.sum_le_sum fun i _ => hx i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at total
  linarith only [total, hjoint]

/-- The finite constants of Theorem 1.1, allowing a shorter final
spatial interval with a different second wall. -/
theorem two_boundaries (k lam cost tc ren near arm full δ δh δd δe : ℝ)
    (hk : 0 < k) (hd : 0 ≤ δ) (hh : δh ≤ δ) (he : δe ≤ δ)
    (hc : cost ≤ 3*(2*k-1)*δ)
    (htc : tc ≤ 2*cost + ren + k*near)
    (hmid : k*arm ≤ tc + lam + 6*k*δ + k*(2*δd + δh))
    (hend : full ≤ arm + 2*δd + δe) :
    full ≤ (lam + ren)/k + near + 20*δ + 4*δd := by
  apply le_of_mul_le_mul_left _ hk
  have hf : k*((lam + ren)/k + near + 20*δ + 4*δd) =
      (lam+ren) + k*near + 20*k*δ + 4*k*δd := by
    field_simp
    ring
  rw [hf]
  linarith only [hc, htc, hmid, hd, mul_le_mul_of_nonneg_left hend hk.le,
    mul_le_mul_of_nonneg_left hh hk.le, mul_le_mul_of_nonneg_left he hk.le]

/-- An affine upper bound attained at an interior point bounds each
opposite endpoint from below, up to a weighted error. -/
theorem opposite_secant (x y U V e a : ℝ) (ha : 0 < a) (hb : a ≤ 1)
    (h₁ : y ≤ V + e)
    (h₂ : a*U + (1-a)*V ≤ a*x + (1-a)*y + e) :
    U - x ≤ (2-a)*e/a := by
  apply (le_div_iff₀ ha).mpr
  linarith only [h₂, mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hb)]

/-- The three affine contributions to the short-arc Rényi bound
cancel before passing to the large number of copies. -/
theorem renyi_cancellation (B r t m : ℝ) :
    B*(r + m - 2*r*m) + B*(r + (2*t-m) - 2*r*(2*t-m))
        - 2*B*(r + t - 2*r*t) = 0 := by ring

end RepeatedBridges

#print axioms RepeatedBridges.extension_cost
#print axioms RepeatedBridges.common_information
#print axioms RepeatedBridges.alternating_copies
#print axioms RepeatedBridges.two_boundaries
#print axioms RepeatedBridges.opposite_secant
#print axioms RepeatedBridges.renyi_cancellation

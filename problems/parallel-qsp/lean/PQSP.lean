import PQSP.Cluster
import PQSP.Spacing
import PQSP.Probes
import PQSP.Ratio
import PQSP.Circles
import PQSP.Heat
import PQSP.Lift
import PQSP.Angles
import PQSP.Lines
import PQSP.Packets
import PQSP.Wave
import PQSP.Mesh
import PQSP.Mismatch
import PQSP.Prices
import PQSP.Powers
import PQSP.Spread
import PQSP.Bands
import PQSP.Orbit
import PQSP.Arms
import PQSP.Reflection
import PQSP.RingPrice
import PQSP.Contacts
import PQSP.Margins
import PQSP.Joint
import PQSP.Join
import PQSP.Clearance
import PQSP.Profile
import PQSP.Six
import PQSP.TwoSites
import PQSP.Quadratic
import PQSP.General
import PQSP.SumFree
import PQSP.Notch
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Direct factorization on the real interval. The proof has no external
root list, genericity, separation, or coefficient rationality hypotheses. -/
noncomputable section
namespace PQSP
open Polynomial Finset

lemma fundamental : HasRoots := fun _ h => Complex.exists_root h

/-- The two-thread bound. Each factor can be evaluated at a distinct
point of the interval. This is equivalent to bounding the product of maxima. -/
theorem two_thread_upper (D : ℕ) (P : ℝ[X]) (hd : P.natDegree = 2*D)
    (hp : ∀ x, 0 ≤ P.eval x) (h1 : ∀ x : ℝ, |x| ≤ 1 → P.eval x ≤ 1) :
    ∃ F G : ℂ[X], F.natDegree ≤ (D+1)/2 ∧ G.natDegree ≤ (D+1)/2 ∧
      (∀ x : ℝ, P.eval x = ‖F.eval (x:ℂ)‖^2 * ‖G.eval (x:ℂ)‖^2) ∧
      ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
        ‖F.eval (x:ℂ)‖ * ‖G.eval (y:ℂ)‖ ≤ Real.exp 2 * (8*(max 1 D:ℕ):ℝ)^122472 :=
  explicit_pair fundamental D P hd hp h1

/-- A uniform upper bound for k threads, using M=ceil(D/k) and min(k,D).
See uniform_lower for the reverse inequality up to factors in the logarithm. -/
theorem uniform_upper (D k : ℕ) (hd : 0 < D) (hk : 0 < k)
    (P : ℝ[X]) (hdeg : P.natDegree = 2*D)
    (hp : ∀ x, 0 ≤ P.eval x) (h1 : ∀ x : ℝ, |x| ≤ 1 → P.eval x ≤ 1) :
    ∃ F : Fin k → ℂ[X], (∀ j, (F j).natDegree ≤ (D+k-1)/k) ∧
      (∀ x : ℝ, P.eval x = ∏ j, ‖(F j).eval (x:ℂ)‖^2) ∧
      ∀ x : Fin k → ℝ, (∀ j, |x j| ≤ 1) →
        ∏ j, ‖(F j).eval (x j:ℂ)‖ ≤
          (Real.exp 2 * (40*(((D+k-1)/k:ℕ):ℝ))^122472)^(min k D-1) :=
  balanced_bound fundamental D k hd hk P hdeg hp h1

/-- The exchange proof sharpens the dependence on D to a quadratic.
The two evaluation points are independent. -/
theorem quadratic_upper (D : ℕ) (hD : 0 < D) (P : ℝ[X])
    (hd : P.natDegree = 2*D) (hp : ∀ x, 0 ≤ P.eval x)
    (h1 : ∀ x : ℝ, |x| ≤ 1 → P.eval x ≤ 1) :
    ∃ F G : ℂ[X], F.natDegree ≤ (D+1)/2 ∧ G.natDegree ≤ (D+1)/2 ∧
      (∀ x : ℝ, P.eval x = ‖F.eval (x:ℂ)‖^2 * ‖G.eval (x:ℂ)‖^2) ∧
      ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
        ‖F.eval (x:ℂ)‖ * ‖G.eval (y:ℂ)‖ ≤ 400*(((D+1)/2:ℕ):ℝ)^2 :=
  Exchange.bounded_pair fundamental D hD P hd hp h1

end PQSP

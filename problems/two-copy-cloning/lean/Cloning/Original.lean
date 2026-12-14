import Cloning.Four
import Cloning.Recipient

/-! # The Naig–Fenner upper bound and a cubic strategy

This is the unrestricted comparison from Corollary 5.1 of arXiv:2608.00930.
The lower score is attained with the four-cycle completion of the
three-cycle strategy in Cloning.Circuit. -/

namespace Cloning.Game
open Matrix
noncomputable section

variable {n m : ℕ}

def event (A : X → Mat (Player n)) (B : X → Mat (Player m)) (x : X) :=
  pullback (both (A x) (B x)) (check x)

theorem event_projection {A : X → Mat (Player n)} {B : X → Mat (Player m)}
    (ha : ∀ x, reversible (A x)) (hb : ∀ x, reversible (B x)) (x : X) :
    projection (event A B x) :=
  pull_proj (joint_unitary (ha x) (hb x)) (check_projection x)

theorem event_pair {A : X → Mat (Player n)} {B : X → Mat (Player m)}
    {d : Mat (World n m)} (hd : density d)
    (ha : ∀ x, reversible (A x)) (hb : ∀ x, reversible (B x))
    (x y : X) (u v : Bool)
    (x1 : u = true → x.1 = 0) (x2 : v = true → x.2 = 0)
    (y1 : u = true → y.1 = 1) (y2 : v = true → y.2 = 1)
    (p q : ℝ) (hq : 0 < q) (hp : p*q = overlapCost u v) :
    cross d (event A B x) (event A B y) ≤ p * avg d (event A B x) + q * avg d (event A B y) := by
  let W := both (A x) (B y)
  have hw : reversible W := joint_unitary (ha x) (hb y)
  let L := pullback W (portion 0 u v)
  let R := pullback W (portion 1 u v)
  have l : projection L := pull_proj hw (portion_proj _ _ _)
  have r : projection R := pull_proj hw (portion_proj _ _ _)
  have f := event_projection ha hb
  have pa : event A B x * L = event A B x := by
    have g : L = pullback (both (A x) (B x)) (portion 0 u v) := by
      unfold L W
      rw [disregard_b (hb y), disregard_b (hb x)]
    rw [g, event, pull_mul (joint_unitary (ha x) (hb x)), absorb x1 x2]
  have qb : event A B y * R = event A B y := by
    have g : R = pullback (both (A y) (B y)) (portion 1 u v) := by
      unfold R W
      rw [disregard_a (ha x), disregard_a (ha y)]
    rw [g, event, pull_mul (joint_unitary (ha y) (hb y)), absorb y1 y2]
  have ap := congrArg Matrix.conjTranspose pa
  rw [conjTranspose_mul, l.1, (f x).1] at ap
  have bq := congrArg Matrix.conjTranspose qb
  rw [conjTranspose_mul, r.1, (f y).1] at bq
  apply compression_bound hd (f x) (f y) r pa ap bq qb hq
  unfold L R
  rw [pull_mul hw, pull_mul hw, hp, portion_product, pullback, pullback,
    Matrix.mul_smul, Matrix.smul_mul]

theorem event_value (A : X → Mat (Player n)) (B : X → Mat (Player m))
    (d : Mat (World n m)) (x : X) :
    (check x * both (A x) (B x) * d * (both (A x) (B x)).conjTranspose).trace.re =
    avg d (event A B x) := by
  rw [Matrix.trace_mul_cycle, avg, event, pullback, ← Matrix.mul_assoc]

theorem original_bound {p : ℝ} (ht : p ∈ attainable) : p ≤ originalUpper := by
  obtain ⟨n,m,_,_,d,A,B,hd,ha,hb,rfl⟩ := ht
  obtain ⟨h1,h2,h3⟩ := weights
  have h4 : rightWeight * leftWeight = 1/4 := by rwa [mul_comm]
  have E := event_projection ha hb
  have G := event_pair hd ha hb
  unfold score
  simp only [event_value]
  rw [Circuit.four]
  apply four_comparison hd (E _) (E _) (E _) (E _)
  · exact G _ _ false true (by decide) (by decide) (by decide) (by decide)
      _ _ h2 (by simpa [overlapCost] using h3)
  · exact G _ _ true false (by decide) (by decide) (by decide) (by decide)
      _ _ h2 (by simpa [overlapCost] using h3)
  · exact G _ _ true true (by decide) (by decide) (by decide) (by decide)
      _ _ (by norm_num) (by norm_num [overlapCost])
  · exact G _ _ true false (by decide) (by decide) (by decide) (by decide)
      _ _ (by norm_num) (by norm_num [overlapCost])
  · exact G _ _ true false (by decide) (by decide) (by decide) (by decide)
      _ _ h1 (by simpa [overlapCost] using h4)
  · exact G _ _ false true (by decide) (by decide) (by decide) (by decide)
      _ _ h1 (by simpa [overlapCost] using h4)

theorem unrestricted_interval {s : ℝ} (h : Root s) :
    (s+4)/16 ≤ sSup attainable ∧ sSup attainable ≤ (11 + Real.sqrt 65)/32 :=
  ⟨lower_bound h, csSup_le ⟨_, Circuit.achievable h⟩ (fun _ => original_bound)⟩

end
end Cloning.Game

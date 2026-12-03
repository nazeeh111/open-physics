import WardVariance
import Mathlib.Data.Fintype.Prod

/-! Finite two-replica covariance and cancellation by switching on the
disconnected event of a decoration. All observables are real. -/
namespace ReplicaSwitch
open scoped BigOperators
open WardVariance

variable {X D : Type*} [Fintype X] [Fintype D]

private theorem mean_const (P : Law X) (a : ℝ) : mean P (fun _ => a) = a := by
  simp [mean, ← Finset.sum_mul, P.mass]

private theorem mean_sub (P : Law X) (f g : X → ℝ) :
    mean P (fun x => f x - g x) = mean P f - mean P g := by
  simp [mean, mul_sub, Finset.sum_sub_distrib]

private theorem mean_mul_const (P : Law X) (f : X → ℝ) (a : ℝ) :
    mean P (fun x => f x * a) = mean P f * a := by
  simp [mean, ← mul_assoc, Finset.sum_mul]

private theorem mean_const_mul (P : Law X) (a : ℝ) (f : X → ℝ) :
    mean P (fun x => a * f x) = a * mean P f := by
  simpa only [mul_comm a] using mean_mul_const P f a

/-- Two independent draws express twice the covariance as the mean of
the product of their observable differences. -/
theorem replica_identity (P : Law X) (f g : X → ℝ) :
    (∑ xy : X × X, P.weight xy.1 * P.weight xy.2 *
      ((f xy.1 - f xy.2) * (g xy.1 - g xy.2))) = 2 * covariance P f g := by
  let A := fun x => f x - mean P f
  let B := fun x => g x - mean P g
  have zeroA : mean P A = 0 := by simp [A, mean_sub, mean_const]
  have zeroB : mean P B = 0 := by simp [B, mean_sub, mean_const]
  have expand (x y : X) : (f x - f y) * (g x - g y) =
      (A x * B x - A x * B y) - (A y * B x - A y * B y) := by dsimp [A,B]; ring
  have inner (x : X) : mean P (fun y => (f x - f y) * (g x - g y)) =
      A x * B x + covariance P f g := by
    simp_rw [expand, mean_sub]
    rw [mean_const, mean_const_mul, mean_mul_const, zeroA, zeroB]
    change _ - (_ - covariance P f g) = _
    ring
  rw [Fintype.sum_prod_type]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  change (∑ x, P.weight x * mean P (fun y => (f x - f y) * (g x - g y))) = _
  simp_rw [inner, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, P.mass, one_mul]
  change covariance P f g + covariance P f g = _
  ring

/-- A decoration is sampled conditionally on the two independent draws. -/
def weight (P : Law X) (q : X × X → D → ℝ) (z : (X × X) × D) :=
  P.weight z.1.1 * P.weight z.1.2 * q z.1 z.2

def diff (f : X → ℝ) (z : (X × X) × D) := f z.1.1 - f z.1.2

theorem marginalize (P : Law X) (q : X × X → D → ℝ) (mass : ∀ xy, ∑ d, q xy d = 1)
    (h : X × X → ℝ) :
    ∑ z : (X × X) × D, weight P q z * h z.1 =
      ∑ xy : X × X, P.weight xy.1 * P.weight xy.2 * h xy := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro xy _
  calc
    _ = ∑ d : D, (P.weight xy.1 * P.weight xy.2 * h xy) * q xy d := by
      apply Finset.sum_congr rfl
      intro d _
      dsimp [weight]
      ring
    _ = _ := by rw [← Finset.mul_sum, mass, mul_one]

/-- A weight-preserving involution that negates one observable difference
and preserves the other on disconnected states cancels that entire sum. -/
theorem disconnected_cancels {W : Type*} [Fintype W] (w a b : W → ℝ)
    (connected : W → Bool) (swap : W → W) (inv : Function.Involutive swap)
    (weights : ∀ z, w (swap z) = w z) (event : ∀ z, connected (swap z) = connected z)
    (source : ∀ z, connected z = false → a (swap z) = -a z)
    (sink : ∀ z, connected z = false → b (swap z) = b z) :
    (∑ z, w z * (a z * b z)) = ∑ z, if connected z then w z * (a z * b z) else 0 := by
  let rem (z : W) := if connected z then 0 else w z * (a z * b z)
  have sign (z : W) : rem (swap z) = - rem z := by
    cases hz : connected z <;> simp [rem, event, weights, hz, source, sink]
  have h := inv.bijective.sum_comp rem
  simp_rw [sign, Finset.sum_neg_distrib] at h
  have hz : ∑ z, rem z = 0 := by linarith
  calc
    _ = ∑ z, ((if connected z then w z * (a z * b z) else 0) + rem z) := by
      apply Finset.sum_congr rfl
      intro z _
      cases hz : connected z <;> simp [rem, hz]
    _ = _ := by rw [Finset.sum_add_distrib, hz, add_zero]

/-- The connected event probability bounds the covariance with sharp
difference-product prefactor 2 for this argument. The probability of
connectivity and the construction of the switch are inputs. -/
theorem covariance_bound (P : Law X) (q : X × X → D → ℝ)
    (qpos : ∀ xy d, 0 ≤ q xy d) (mass : ∀ xy, ∑ d, q xy d = 1)
    (f g : X → ℝ) (M N : ℝ)
    (hf : ∀ x, |f x| ≤ M) (hg : ∀ x, |g x| ≤ N)
    (connected : (X × X) × D → Bool) (swap : (X × X) × D → (X × X) × D)
    (inv : Function.Involutive swap) (weights : ∀ z, weight P q (swap z) = weight P q z)
    (event : ∀ z, connected (swap z) = connected z)
    (source : ∀ z, connected z = false → diff f (swap z) = -diff f z)
    (sink : ∀ z, connected z = false → diff g (swap z) = diff g z) :
    |covariance P f g| ≤ 2 * M * N * ∑ z, if connected z then weight P q z else 0 := by
  have rep := (marginalize P q mass (fun xy => (f xy.1 - f xy.2) * (g xy.1 - g xy.2))).trans
    (replica_identity P f g)
  have sw := disconnected_cancels (weight P q) (diff f) (diff g) connected swap inv weights event source sink
  have htwice : 2 * covariance P f g = _ := rep.symm.trans sw
  have weights_pos (z : (X × X) × D) : 0 ≤ weight P q z :=
    mul_nonneg (mul_nonneg (P.nonneg _) (P.nonneg _)) (qpos _ _)
  have delta (v : X → ℝ) (K : ℝ) (hK : ∀ x, |v x| ≤ K) (z : (X × X) × D) :
      |diff v z| ≤ K + K := by
    exact (abs_sub_le (v z.1.1) 0 (v z.1.2)).trans (by simpa using add_le_add (hK z.1.1) (hK z.1.2))
  have bound : |2 * covariance P f g| ≤
      ((M+M)*(N+N)) * ∑ z, if connected z then weight P q z else 0 := by
    rw [htwice, Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro z _
    cases hc : connected z
    · simp [hc]
    · simp only [hc, if_true, Bool.true_eq, abs_mul, abs_of_nonneg (weights_pos z)]
      rw [mul_comm ((M+M)*(N+N))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (delta f M hf z) (delta g N hg z) (abs_nonneg _) (by linarith [abs_nonneg (f z.1.1), hf z.1.1])) (weights_pos z)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at bound
  linarith [bound]

/-- On a fair bit, take both observables to be its sign and connect precisely
when the two draws disagree. The identity switch is valid on the
disconnected event since both differences then vanish. -/
theorem factor_attained :
    let fair : Law Bool := ⟨fun _ => 1/2, fun _ => by norm_num, by norm_num⟩
    let spin : Bool → ℝ := fun b => if b then 1 else -1
    covariance fair spin spin = 1 ∧
      (∑ xy : Bool × Bool, if xy.1 ≠ xy.2 then fair.weight xy.1 * fair.weight xy.2 else 0) =
        1/2 := by
  norm_num [covariance, mean, Fintype.sum_prod_type]

/-- Scalar arithmetic for the coarse path count once its analytic
activity and remainder estimates have supplied rho and q. -/
theorem coarse_count (rho q : ℝ) (hr : rho ≤ 1 / 25) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 256) :
    (1 + 2 * rho) / (1 - 2 * rho) ≤ 27 / 23 ∧
    56 * q * 2 * (3 / 2) * ((1 + 2 * rho) / (1 - 2 * rho)) ≤ 567 / 736 ∧
    (567 / 736 : ℝ) < 1 := by
  have hden : 0 < 1 - 2 * rho := by linarith
  have hk : (1 + 2 * rho) / (1 - 2 * rho) ≤ 27 / 23 :=
    (div_le_iff₀ hden).mpr (by linarith)
  refine ⟨hk, ?_, by norm_num⟩
  calc
    _ ≤ 56 * q * 2 * (3 / 2) * (27 / 23) := mul_le_mul_of_nonneg_left hk (by positivity)
    _ ≤ _ := by linarith

/-- Mass of an event in a finite probability space. -/
def eventMass {W : Type*} [Fintype W] (P : Law W) (e : W → Bool) : ℝ :=
  ∑ z, if e z then P.weight z else 0

/-- Composing any event with a probability-weight-preserving involution
preserves its mass, including events depending only on one switched marginal. -/
theorem switched_mass {W : Type*} [Fintype W] (P : Law W) (swap : W → W)
    (inv : Function.Involutive swap) (weights : ∀ z, P.weight (swap z) = P.weight z)
    (e : W → Bool) : eventMass P (fun z => e (swap z)) = eventMass P e := by
  have h := inv.bijective.sum_comp (fun z => if e z then P.weight z else 0)
  simpa only [eventMass, weights] using h

/-- A split face is covered by a bad switched event and seven fixed mixed
patterns. The cover may overlap and the switch may depend on the full state. -/
theorem split_face_bound {W : Type*} [Fintype W] (P : Law W) (swap : W → W)
    (inv : Function.Involutive swap) (weights : ∀ z, P.weight (swap z) = P.weight z)
    (split bad : W → Bool) (mixed : Fin 7 → W → Bool) (d h : ℝ)
    (cover : ∀ z, split z = true → bad (swap z) = true ∨ ∃ i, mixed i z = true)
    (hb : eventMass P bad ≤ d) (hm : ∀ i, eventMass P (mixed i) ≤ h) :
    eventMass P split ≤ d + 7 * h := by
  let term (e : W → Bool) (z : W) := if e z then P.weight z else 0
  let switched := fun z => bad (swap z)
  have pos (e : W → Bool) (z : W) : 0 ≤ term e z := by
    cases he : e z <;> simp [term, he, P.nonneg]
  have localBound (z : W) : term split z ≤ term switched z + ∑ i, term (mixed i) z := by
    have hsum : 0 ≤ ∑ i, term (mixed i) z := Finset.sum_nonneg (fun (i : Fin 7) _ => pos (mixed i) z)
    cases hs : split z with
    | false => simpa only [term, hs, Bool.false_eq_true, if_false] using
        add_nonneg (pos switched z) hsum
    | true =>
      rcases cover z hs with ha | ⟨i, hi⟩
      · have eqv : term split z = term switched z := by simp [term, hs, switched, ha]
        exact eqv.le.trans (le_add_of_nonneg_right hsum)
      · have eqv : term split z = term (mixed i) z := by simp [term, hs, hi]
        have single := Finset.single_le_sum (f := fun j => term (mixed j) z)
          (fun j _ => pos (mixed j) z) (Finset.mem_univ i)
        exact eqv.le.trans (single.trans (le_add_of_nonneg_left (pos switched z)))
  calc
    _ ≤ ∑ z, (term switched z + ∑ i, term (mixed i) z) :=
      Finset.sum_le_sum (fun z _ => localBound z)
    _ = eventMass P switched + ∑ i, eventMass P (mixed i) := by
      rw [Finset.sum_add_distrib, Finset.sum_comm (s := (Finset.univ : Finset W)) (t := (Finset.univ : Finset (Fin 7)))]
      rfl
    _ ≤ d + ∑ _i : Fin 7, h :=
      add_le_add ((switched_mass P swap inv weights bad).le.trans hb)
        (Finset.sum_le_sum (fun i _ => hm i))
    _ = _ := by simp

#print axioms replica_identity
#print axioms marginalize
#print axioms disconnected_cancels
#print axioms covariance_bound
#print axioms factor_attained
#print axioms coarse_count
#print axioms switched_mass
#print axioms split_face_bound
end ReplicaSwitch

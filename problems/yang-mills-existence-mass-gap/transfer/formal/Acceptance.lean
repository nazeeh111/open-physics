import Band
import Advance
import Wall
import Filter
import Count
import Sectors
import Prediction
import Bridge
import Transfer
import Ratios
import Variance
import Thermal
import Score

/-!
Independent endpoint tests. The first two challenges spell out the
measurement, generator relation, and resolvent. In particular the
requested spectrum is not defined by the sign of the test.
-/

noncomputable section
open scoped InnerProductSpace ComplexOrder
open YangMills.Transfer
namespace Challenge
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def gram (W : Heat E) {n : ℕ} (v : Fin n → E) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ⟪v i, W.S t (v j)⟫_ℂ

def physicalTest (W : Heat E) (S : Set E) (s h r : ℝ) : Prop :=
  ∀ n : ℕ, ∀ v : Fin n → E, (∀ i, v i ∈ S) →
    Matrix.PosSemidef ((r : ℂ) • gram W v s + gram W v (s + 2*h)
      - ((1 : ℂ) + r) • gram W v (s + h))

def inverseAt (H : Hamiltonian E) (z : ℂ) : Prop :=
  ∃ U : E →L[ℂ] H.graph,
     (∀ p : H.graph, U (p.val.2 - z • p.val.1) = p) ∧
      ∀ y : E, (U y).val.2 - z • (U y).val.1 = y

def related (W : Heat E) (H : Hamiltonian E) : Prop :=
  ∀ p : H.graph, HasDerivWithinAt (fun t : ℝ => W.S t p.val.1)
    (-p.val.2) (Set.Ici 0) 0

theorem resolvent_test (W : Heat E) (H : Hamiltonian E) (S : Set E)
    (s h r : ℝ) (hd : Dense S) (hs : 0 < s) (hh : 0 < h)
    (hr : 0 < r) (hr1 : r < 1) (law : related W H) :
    physicalTest W S s h r ↔
      ∀ e : ℝ, 0 < e → e < -Real.log r / h → inverseAt H (e : ℂ) := by
  change ThreeTime W S s h r ↔ _
  rw [threeTime_iff_gap W H hd hs.le hh hr hr1 law]
  constructor
  · intro hx e he hu
    by_contra hno
    exact hx e he hu hno
  · intro hx e he hu hv
    exact hv (hx e he hu)

/-- Nonzero spectrum is demanded independently of the lower bound. -/
theorem vacuum_and_mass (W : Heat E) (H : Hamiltonian E) (S : Set E)
    (s h r : ℝ) (hd : Dense S) (hs : 0 < s) (hh : 0 < h)
    (hr : 0 < r) (hr1 : r < 1) (law : related W H)
    (sign : physicalTest W S s h r)
    (Ω : E) (ho : ‖Ω‖ = 1)
    (hv : ∀ x : E, (x, (0 : E)) ∈ H.graph ↔ ∃ c : ℂ, x = c • Ω)
    (w : E) (t : ℝ) (ht : 0 ≤ t) (hn : W.S t w ≠ w) :
    (¬ inverseAt H 0) ∧ W.S h Ω = Ω ∧
    (∀ x, ⟪Ω,x⟫_ℂ = 0 → ‖W.S h x‖ ≤ r * ‖x‖) ∧
    ∃ m : ℝ, 0 < -Real.log r / h ∧ -Real.log r / h ≤ m ∧
      (¬ inverseAt H (m : ℂ)) ∧
      ∀ z : ℂ, (¬ inverseAt H z) → z = 0 ∨ ((z.re : ℂ) = z ∧ m ≤ z.re) := by
  obtain ⟨h0,hv',hc⟩ := vacuum_contraction W H hd hs.le hh hr hr1 law sign (Ω:=Ω) ⟨ho,hv⟩
  obtain ⟨hp,hl,he,ha⟩ := physical_mass W H hd hs.le hh hr hr1 law sign ht hn
  exact ⟨h0,hv',hc,H.mass,hp,hl,he,ha⟩

end Challenge

namespace Challenge
open YangMills.Variance
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The numerical budget of the cell comparison, with k = retained ratio,
t = available within-cell margin per block. -/
theorem lift {J : Type*} [Fintype J] (P C W : Obs F)
    (e t k target micro coarse : ℝ) (S : J → Block P e)
    (hWP : ∀ x, P.act (W.act x) = W.act x)
    (hWC : ∀ x, C.act (W.act x) = W.act x)
    (labels : ∀ y, P.act y = y → coarse * ‖y - W.act y‖ ^ 2 ≤ ∑ j, ‖y - (S j).A.act y‖ ^ 2)
    (cells : ∀ y, P.act y = 0 → micro * ‖y‖ ^ 2 ≤ ∑ j, ‖y - (S j).U.act y‖ ^ 2)
    (ht : 0 < t) (hk : 0 ≤ k) (hl : 0 ≤ target)
    (budget : e^2 ≤ (1-e^2-k)*t) (cost : target ≤ k*coarse)
    (slack : target + Fintype.card J*t ≤ micro) (x : F) :
    target*‖x - C.act x‖^2 ≤ ∑ j, ‖x - (S j).B.act x‖^2 :=
  comparison C W S hWP hWC labels cells ht hk hl budget cost slack x

open YangMills.Ratios

theorem through_mixture {Z : Type*} [TopologicalSpace Z] (L : Average Z)
    (d : ℕ → Z → ℝ) (ct : ∀ k, Continuous (d k))
    (hp : ∀ z k, 0 ≤ d k z) (hc : ∀ z k, d (k+1) z ^ 2 ≤ d k z * d (k+2) z)
    (r B : ℝ) (hr : 0 < r) (hb : ∀ k, L.val (d k) ≤ r^k * B)
    (z : Z) : d 1 z ≤ r * d 0 z :=
  phase_bound L d ct (fun y => ⟨hp y,hc y⟩) hr hb z

open YangMills.Thermal

def measureAt {I : Type*} [Fintype I] (b : I → I → ℝ) (E : I → ℝ) (T t : ℝ) :=
  ∑ i, ∑ j, b i j * (Real.exp (-T*E i) * Real.exp (-t*(E j-E i)))

theorem both_endpoints {I : Type*} [Fintype I] (b : I → I → ℝ) (E : I → ℝ)
    (T t h m M c : ℝ) (hb : ∀ i j, 0 ≤ b i j)
    (hT : 0 ≤ T) (ht : 0 ≤ t) (hh : 0 ≤ h) (hm : 0 ≤ m)
    (hr : (∑ i, (∑ j, b i j)^2) ≤ M)
    (hc : (∑ j, (∑ i, b i j)^2) ≤ M) :
    -(h*(1+Real.exp (T*m))*Real.sqrt (M*∑ i, (Real.exp (-T*E i)*|E i-c|)^2)) ≤
    Real.exp (-h*m) * measureAt b E T t + measureAt b E T (t+2*h) -
      (1+Real.exp (-h*m))*measureAt b E T (t+h) :=
  finite_three E b c hb hT ht hh hm hr hc

end Challenge
#print axioms Challenge.resolvent_test
#print axioms Challenge.vacuum_and_mass
#print axioms Challenge.lift
#print axioms Challenge.through_mixture
#print axioms Challenge.both_endpoints
#print axioms YangMills.Ratios.same_three
#print axioms YangMills.Variance.rare_event
#print axioms YangMills.Variance.patch_absorb
#print axioms YangMills.Ratios.raw_of_covariance_bound

namespace Challenge
open YangMills.Score

theorem two_lengths {I : Type*} [Fintype I] (U : Mat I) (k f E : I → ℝ)
    (o : orth U) (hp : ∀ i j, 0 < kernel U k i j) (c : ℝ)
    (mean : (∑ i, weight k f i * E i) = c * ∑ i, weight k f i) :
    covariance (kernel U k) (kernel U f) (score U k E) (score U k E) =
     (∑ i, weight k f i) * ∑ i, weight k f i * (E i - c)^2 :=
  (thermal_identity U k f E o hp).trans (centered_eq _ E c mean)

end Challenge
#print axioms Challenge.two_lengths
#print axioms YangMills.Score.dispersion

namespace Challenge
open YangMills.Ratios YangMills.Bridge

/- The label type I refers to complete probes, including finite linear
combinations. Hilbert spaces may vary with phase. -/
variable {Z I : Type*} [TopologicalSpace Z] {V : Z → Type*}
  [∀ z, NormedAddCommGroup (V z)] [∀ z, InnerProductSpace ℂ (V z)]
  [∀ z, CompleteSpace (V z)]

def differenceAt (W : ∀ z, Heat (V z)) (word : ∀ z, I → V z)
    (s h : ℝ) (i : I) (n : ℕ) (z : Z) :=
  (⟪word z i, (W z).S (s+n*h) (word z i)⟫_ℂ).re -
    (⟪word z i, (W z).S (s+((n+1:ℕ):ℝ)*h) (word z i)⟫_ℂ).re

/-- This assumption is on ordinary real sequences at separate approximation
stages. It is the remaining analytic input, not an estimate proved for the
interacting Wilson construction. -/
def observations (L : Average Z) (W : ∀ z, Heat (V z))
    (word : ∀ z, I → V z) (s h r : ℝ) : Prop :=
  ∀ (i : I) (j : ℕ) (ε : ℝ), 0 < ε → ∃ c : ℕ → ℝ, ∃ C : ℝ,
    (∀ k, 0 ≤ c k - c (k+1)) ∧
    (∀ k, (c (k+1)-c (k+2))^2 ≤ (c k-c (k+1)) * (c (k+2)-c (k+3))) ∧
    (∀ k, c k-c (k+1) ≤ r^k*C) ∧
    c 0-c 1 ≤ L.val (differenceAt W word s h i j)+ε ∧
    L.val (differenceAt W word s h i (j+1)) ≤ c 1-c 2+ε

/-- No equality of the different Hilbert spaces or positive atom in
the averaging law is used. The conclusion includes every finite complex
family, and gives actual continuous two-sided inverses below threshold. -/
theorem all_phases (L : Average Z) (W : ∀ z, Heat (V z))
    (H : ∀ z, Hamiltonian (V z)) (word : ∀ z, I → V z)
    (s h r : ℝ) (hs : 0 < s) (hh : 0 < h) (hr : 0 < r) (hr1 : r < 1)
    (law : ∀ z, related (W z) (H z)) (hd : ∀ z, DenseRange (word z))
    (ct : ∀ i n, Continuous (differenceAt W word s h i n))
    (obs : observations L W word s h r) (z : Z) :
    physicalTest (W z) Set.univ s h r ∧
      ∀ a : ℝ, 0 < a → a < -Real.log r/h → inverseAt (H z) (a:ℂ) := by
  have hsign : ThreeTime (W z) Set.univ s h r := by
    apply YangMills.Bridge.sign (W z) (D:=Set.range (word z)) (hd z) hs.le hh.le
    rintro _ ⟨i,rfl⟩
    let d := differenceAt W word s h i
    have step (j : ℕ) : L.val (d (j+1)) ≤ r*L.val (d j) := by
      apply YangMills.Bridge.approx hr
      intro ε he
      obtain ⟨c,C,hn,hc,hb,hu,hl⟩ := obs i j ε he
      exact ⟨Dec c,C,⟨hn,hc⟩,hb,hu,hl⟩
    have bound (n : ℕ) : L.val (d n) ≤ r^n * L.val (d 0) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ',mul_assoc]
        exact (step n).trans (mul_le_mul_of_nonneg_left ih hr.le)
    exact phase_bound L d (ct i)
      (fun y => differences (W y) (word y i) hs.le hh.le) hr bound z
  exact ⟨hsign, (resolvent_test (W z) (H z) Set.univ s h r dense_univ
    hs hh hr hr1 (law z)).mp hsign⟩

end Challenge

#print axioms Challenge.all_phases

namespace Challenge
open YangMills.Ratios YangMills.Advance

variable {Z I A : Type*} [TopologicalSpace Z] {V : Z → Type*}
  [∀ z, NormedAddCommGroup (V z)] [∀ z, InnerProductSpace ℂ (V z)]
  [∀ z, CompleteSpace (V z)]

/-- This endpoint starts at conditional projection experiments. The
unresolved comparison concerns the readings, the common physical words
and a local correlation test. No decay rate on the input readings is
given. The finite experiments have real Hilbert spaces G, distinct
from the complex physical spaces V. -/
theorem from_experiments (G : A → Type*) [∀ a, NormedAddCommGroup (G a)]
    [∀ a, InnerProductSpace ℝ (G a)]
    (L : Average Z) (W : ∀ z, Heat (V z)) (H : ∀ z, Hamiltonian (V z))
    (word : ∀ z, I → V z) (s h c : ℝ) (hs : 0 < s) (hh : 0 < h)
    (hc : 0 < c) (hhalf : 2*c^2 < 1)
    (law : ∀ z, related (W z) (H z)) (hd : ∀ z, DenseRange (word z))
    (ct : ∀ i n, Continuous (differenceAt W word s h i n))
    (obs : ∀ (i : I) (j : ℕ) (ε : ℝ), 0 < ε → ∃ x : ℕ → ℝ, ∃ B : ℝ,
       Reading G x c B ∧ LogConvex (Dec x) ∧
       x 0 - x 1 ≤ L.val (differenceAt W word s h i j)+ε ∧
       L.val (differenceAt W word s h i (j+1)) ≤ x 1-x 2+ε) (z : Z) :
    physicalTest (W z) Set.univ s h (c^2/(1-c^2)) ∧
      ∀ a : ℝ, 0 < a → a < -Real.log (c^2/(1-c^2))/h → inverseAt (H z) (a:ℂ) := by
  have hp : 0 < 1-c^2 := by linarith
  have hr : 0 < c^2/(1-c^2) := div_pos (pow_pos hc 2) hp
  have hr1 : c^2/(1-c^2) < 1 := by
    rw [div_lt_iff₀ hp]
    linarith
  apply all_phases L W H word s h _ hs hh hr hr1 law hd ct _ z
  intro i j ε he
  obtain ⟨x,B,readings,shape,first,last⟩ := obs i j ε he
  have loss' := YangMills.Advance.loss x (c^2) B (c^2/(1-c^2))
    (sq_nonneg _) hhalf (mul_div_cancel₀ _ hp.ne') (samples G x readings)
  exact ⟨x,B,shape.1,shape.2,loss',first,last⟩
end Challenge
#print axioms Challenge.from_experiments

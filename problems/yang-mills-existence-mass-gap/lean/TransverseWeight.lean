import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Two parts of "Transverse averages and spectral weight near the light cone".

Apply 'extendDichotomy' with X the joint Schwartz test space, compact tests D,
and U (k,j) n the open test 2^(-n/(2k)) ‖T_n f‖ < 1/j. The predicate P is
boundedness of the dyadic norms, or convergence to zero for unscaled tests.
The proof needs neither a uniform support radius nor a uniform bound on D.

'powerIteration' checks the recurrence arising from the mixed product and
the half-harmonic-measure continuation. The Wightman estimates are inputs.
-/

namespace TransverseWeight

variable {X ι : Type*} [TopologicalSpace X] [AddCommGroup X]
  [IsTopologicalAddGroup X] [BaireSpace X] [Countable ι]

theorem extendDichotomy (D : Set X) (hD : Dense D)
    (U : ι → ℕ → Set X) (hU : ∀ i n, IsOpen (U i n))
    (denseTest : ∀ x ∈ D, ∀ i N, ∃ n ≥ N, x ∈ U i n)
    (P : X → Prop) (sub : ∀ x y, P x → P y → P (x-y))
    (dichotomy : ∀ x, (∀ i N, ∃ n ≥ N, x ∈ U i n) → P x)
    (x : X) : P x := by
  let W : ι × ℕ → Set X := fun i => ⋃ n ≥ i.2, U i.1 n
  have op (i : ι × ℕ) : IsOpen (W i) :=
    isOpen_iUnion fun n => isOpen_iUnion fun _ => hU i.1 n
  have den (i : ι × ℕ) : Dense (W i) := by
    apply hD.mono
    intro y hy
    obtain ⟨n, hn, hu⟩ := denseTest y hy i.1 i.2
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hn, hu⟩⟩
  let h := Homeomorph.addLeft x
  have b : Dense (⋂ i, W i ∩ h ⁻¹' (W i)) :=
    dense_iInter_of_isOpen
      (fun i => (op i).inter ((op i).preimage h.continuous))
      (fun i => (den i).inter_of_isOpen_left ((den i).preimage h.isOpenMap) (op i))
  obtain ⟨y, hy⟩ := b.nonempty
  have z (t : X) (ht : ∀ i, t ∈ W i) : P t := by
    apply dichotomy
    intro i N
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (ht (i, N))
    obtain ⟨hh, hu⟩ := Set.mem_iUnion.mp hn
    exact ⟨n, hh, hu⟩
  have p : P y := z y fun i => (Set.mem_iInter.mp hy i).1
  have q : P (x+y) := z (x+y) fun i => (Set.mem_iInter.mp hy i).2
  simpa only [add_sub_cancel_right] using sub (x+y) y q p

theorem powerIteration (a : ℕ → ℝ) (h : a 0 = 0)
    (step : ∀ j, a (j+1) = (1+3*a j)/4) (j : ℕ) :
    a j = 1 - (3/4:ℝ)^j := by
  induction j with
  | zero => simp [h]
  | succ j ih =>
    rw [step, ih, pow_succ]
    ring

theorem exponentCheck (a b N η p : ℝ) (ha₁ : a ≤ 1)
    (hN : 3 ≤ N) (hη : 0 < η) (hp : 0 < p)
    (cost : (b+2*N)*p < η/8) :
    3*η/16 + b*p + a*(2*N-6)*p < η := by
  have h := mul_le_mul_of_nonneg_right ha₁
    (mul_nonneg (show 0 ≤ 2*N-6 by linarith) hp.le)
  linarith

#print axioms extendDichotomy
#print axioms powerIteration
#print axioms exponentCheck

end TransverseWeight

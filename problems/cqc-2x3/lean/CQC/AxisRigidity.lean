import CQC.AxisBalance

/-! The equality criterion for an ensemble with one fair qubit readout.
No condition is imposed on the number of labels or on their support. -/

noncomputable section
namespace CQC.Entropy.FairEquality
open Finset
open scoped InnerProductSpace ComplexConjugate Classical

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {J K S : Type*} [Fintype J] [Fintype K] [Fintype S]

/-- A common likelihood ratio gives independent probabilities, including
the case of an empty outcome. -/
theorem independent_row {p : J → Fin 2 → ℝ} (hp : ∀ j i, 0 ≤ p j i)
    (ht : ∑ i, secondMarg p i = 1) (j : J) (h : p j 0 / secondMarg p 0 = p j 1 / secondMarg p 1) :
    (∀ i, p j i = firstMarg p j * secondMarg p i) ∧
    p j 0 / secondMarg p 0 = firstMarg p j := by
  let d := p j 0 / secondMarg p 0
  have hd (i : Fin 2) : d = p j i / secondMarg p i := by
    fin_cases i
    · rfl
    · exact h
  have hx (i : Fin 2) : p j i = d * secondMarg p i := by
    by_cases hh : secondMarg p i = 0
    · have hz : p j i ≤ secondMarg p i :=
        single_le_sum (f := fun k => p k i) (fun k _ => hp k i) (mem_univ j)
      rw [hh, mul_zero]
      exact le_antisymm (hz.trans_eq hh) (hp j i)
    rw [hd, div_mul_cancel₀ _ hh]
  have he : firstMarg p j = d := by
    unfold firstMarg
    simp only [hx, ← mul_sum, ht, mul_one]
  exact ⟨fun i => (hx i).trans (by rw [he]),he.symm⟩

theorem independent_zero {I : Type*} [Fintype I] {p : J → I → ℝ}
    (hp : ∀ j i, 0 ≤ p j i)
    (h : ∀ j i, p j i = firstMarg p j * secondMarg p i) : mutualBits p = 0 := by
  let v : J × I → ℝ := Function.uncurry p
  have eq : independent v = v := by
    funext a
    exact (h a.1 a.2).symm
  have e := joint_relative (p := v) (fun a => hp a.1 a.2)
  rw [eq] at e
  change _ = information p at e
  rw [mutualBits, ← e]
  simp [classicalD]

theorem equal_binary {p q : Fin 2 → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, q i = (∑ a, p a)*(1/2))
    (h : p 0 / q 0 = p 1 / q 1) : ∀ i, p i = (∑ a, p a)*(1/2) := by
  rw [hq, hq] at h
  by_cases hn : ∑ a, p a = 0
  · intro i
    rw [hn,zero_mul]
    exact le_antisymm ((single_le_sum (f := p) (fun a _ => hp a) (mem_univ i)).trans_eq hn) (hp i)
  have hv : p 0 = p 1 := (div_left_inj' (mul_ne_zero hn (by norm_num : (1:ℝ)/2 ≠ 0))).mp h
  intro i
  rw [Fin.sum_univ_two]
  fin_cases i
  · change p 0 = _
    linarith only [hv]
  · change p 1 = _
    linarith only [hv]

/-- The equilibrium correction has uniform X diagonal. The second
measurement distinguishes its component blocks without loss. If the
reference has a Z coherence, every original block has uniform X diagonal,
and the corrected Z probabilities already factor. -/
theorem two_measurements (X Z : Basis2 F) (U : J → OrthonormalBasis K ℂ F)
    (V : J → Basis2 F) (T : OrthonormalBasis S ℂ F)
    {u : J → K → ℝ} (hu : ∀ j a, 0 ≤ u j a)
    (hV : ∀ j i a, ‖⟪X i,V j a⟫_ℂ‖^2 = 1/2)
    (hf : ∀ i, avgDiag X (fun j => U j) u i = 1/2) :
    let m := fun j => born (V j) (U j) (u j)
    let v := fun j a => V j a
    let s := avgDiag T v m
    born Z T s = secondMarg (table Z v m) →
    Recovery.entry T s (Z 0) (Z 1) ≠ 0 →
    conditionalBits m - conditionalBits u ≤ mutualBits (table X (fun j => U j) u) →
    bits s - conditionalBits m ≤ mutualBits (table Z v m) →
    mutualBits (table X (fun j => U j) u) = 0 ∧ mutualBits (table Z v m) = 0 := by
  intro m v s fit cross hfirst hsecond
  let p := table Z v m
  let r := table X (fun j => U j) u
  have hm (j : J) (a : Fin 2) : 0 ≤ m j a := born_nonneg (V j) (U j) (hu j) a
  have hp (j : J) (i : Fin 2) : 0 ≤ p j i := born_nonneg Z (V j) (hm j) i
  have hr (j : J) (i : Fin 2) : 0 ≤ r j i := born_nonneg X (U j) (hu j) i
  have same : firstMarg p = firstMarg r := by
    funext j
    exact (born_sum Z (V j).orthonormal (m j)).trans
      ((born_sum (V j) (U j).orthonormal (u j)).trans
        (born_sum X (U j).orthonormal (u j)).symm)
  have hx (i : Fin 2) : secondMarg r i = 1/2 := hf i
  have total : ∑ i, secondMarg p i = 1 := by
    rw [show (∑ i, secondMarg p i) = ∑ j, firstMarg p j from sum_comm, same]
    rw [show (∑ j, firstMarg r j) = ∑ i, secondMarg r i from sum_comm, Fin.sum_univ_two,
      hx, hx]
    norm_num
  have recZ := Recovery.holevo_equality Z T V hm fit hsecond
  have ind (j : J) : (∀ i, p j i = firstMarg p j * secondMarg p i) ∧
      p j 0 / secondMarg p 0 = firstMarg p j :=
    independent_row hp total j (common_factor cross (recZ j 0 1))
  refine ⟨independent_zero (p := r) hr ?_,independent_zero hp (fun j => (ind j).1)⟩
  intro j i
  rw [hx]
  have hsat := correction_saturation X U V hV hu hf hfirst j
  have recX := Recovery.measurement_equality X (U j) (V j) (hu j) (hm j)
    (Pinch.supports _ _ (hu j)) hsat 0 1
  have flat (k : Fin 2) : born X (V j) (m j) k = (∑ a, r j a)*(1/2) := by
    rw [uniform_output X (V j) (hV j)]
    exact congrArg (fun t => t*((1:ℝ)/2))
      ((born_sum (V j) (U j).orthonormal (u j)).trans
        (born_sum X (U j).orthonormal (u j)).symm)
  by_cases h : Recovery.entry (V j) (m j) (X 0) (X 1) = 0
  · have hz := constant_diag X (V j) (m j) ((flat 0).trans (flat 1).symm) h Z
    have off : Recovery.entry (V j) (m j) (Z 0) (Z 1) =
        (↑(p j 0 / secondMarg p 0) : ℂ) * Recovery.entry T s (Z 0) (Z 1) := (recZ j 0 1).1
    rw [hz, (ind j).2, same] at off
    have zero := (mul_eq_zero.mp off.symm).resolve_right cross
    have mass : firstMarg r j = 0 := Complex.ofReal_eq_zero.mp zero
    rw [mass, zero_mul]
    exact le_antisymm ((single_le_sum (f := r j) (fun a _ => hr j a) (mem_univ i)).trans_eq mass)
      (hr j i)
  exact equal_binary (hr j) flat (common_factor h recX) i

end CQC.Entropy.FairEquality

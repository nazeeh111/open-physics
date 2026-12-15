import Battery.WitnessNorm
import Battery.WitnessSupport

/-!
# Realizable lower family for battery locality

For `n ≥ 2`, `Battery.Witness.family` gives a literal finite-qubit instance
with locality `n`, local strength `2`, effective locality `1`, charging norm
`√n`, and commutator norm `2n`. Thus the normalized ratio is `√n`.
The same construction at `n = 1` has strength `1` and ratio `2`.
-/

noncomputable section

namespace Battery.Witness

open Finset Matrix
open scoped Matrix.L2OpNorm

variable {ι : Type} [LinearOrder ι] [Fintype ι]

theorem bSupport_injective : Function.Injective (bSupport (ι := ι)) := by
  intro i j h
  apply (private_mem i j).mp
  rw [h]
  exact (private_mem j j).mpr rfl

omit [Fintype ι] in
theorem cSupport_injective : Function.Injective (cSupport (ι := ι)) := by
  intro i j h
  simpa [cSupport] using h

theorem nativeB_norm (i : ι) : ‖nativeB i‖ = 1 :=
  norm_involution _ (nativeB_star i) (nativeB_square i)

theorem B_norm (i : ι) : ‖B i‖ = 1 :=
  norm_involution _ (B_star i) (B_square i)

theorem C_norm (i : ι) : ‖C i‖ = 1 :=
  norm_involution _ (C_star i) (C_square i)

variable (ι) in
/-- The battery Hamiltonian on the battery alone. -/
def nativeHB : Native ι := ∑ i : ι, nativeB i

variable (ι) in
/-- The extended battery Hamiltonian. -/
def HB : Op ι := ∑ i : ι, B i

variable (ι) in
/-- The full charging Hamiltonian, including auxiliary operations. -/
def HC : Op ι := ∑ i : ι, C i

theorem HB_is_extension (x y : Basis ι) :
    HB ι x y = if x.2 = y.2 then nativeHB ι x.1 y.1 else 0 := by
  by_cases h : x.2 = y.2 <;> simp [HB, nativeHB, Matrix.sum_apply, B_is_extension, h]

theorem nativeHB_star : star (nativeHB ι) = nativeHB ι := by
  rw [nativeHB, star_sum]
  simp_rw [nativeB_star]

theorem HC_star : star (HC ι) = HC ι := by
  rw [HC, star_sum]
  simp_rw [C_star]

/-- The local norm sum uses the native battery matrices. -/
def load (q : Site ι) : ℝ := ∑ i : ι, if q ∈ bSupport i then ‖nativeB i‖ else 0

variable (ι) in
def strength : ℝ := sSup (Set.range (load (ι := ι)))

variable (ι) in
def effective : ℕ := univ.sup fun i : ι => (cSupport i).card

variable (ι) in
def denominator : ℝ := effective ι * strength ι * ‖HC ι‖

variable (ι) in
def ratio : ℝ := ‖HB ι * HC ι - HC ι * HB ι‖ / denominator ι

theorem load_private (j : ι) : load (.inl j) = 1 := by
  simp [load, private_mem, nativeB_norm]

theorem load_edge (p : Edge ι) : load (.inr p) = 2 := by
  have h : p.val.1 ≠ p.val.2 := p.property.ne
  have hterm (i : ι) :
      (if Sum.inr p ∈ bSupport i then ‖nativeB i‖ else 0) =
        (if i = p.val.1 then (1 : ℝ) else 0) + (if i = p.val.2 then 1 else 0) := by
    simp only [nativeB_norm, edge_mem]
    by_cases ha : i = p.val.1
    · subst i
      simp [h]
    · simp [ha]
  unfold load
  simp_rw [hterm]
  rw [sum_add_distrib]
  norm_num

theorem effective_one [Nonempty ι] : effective ι = 1 := by
  unfold effective
  simp_rw [cSupport_card]
  exact Finset.sup_const univ_nonempty 1

theorem strength_two [Nontrivial ι] : strength ι = 2 := by
  unfold strength
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨a, b, hab⟩ := exists_pair_ne ι
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨.inr ⟨(a, b), h⟩, load_edge _⟩
    · exact ⟨.inr ⟨(b, a), h⟩, load_edge _⟩
  · rintro _ ⟨q, rfl⟩
    cases q with
    | inl j => rw [load_private]; norm_num
    | inr p => exact (load_edge p).le

theorem strength_one [Unique ι] : strength ι = 1 := by
  unfold strength
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨.inl default, load_private _⟩
  · rintro _ ⟨q, rfl⟩
    cases q with
    | inl j => exact (load_private j).le
    | inr p => exact False.elim (p.property.ne (Subsingleton.elim _ _))

theorem HC_norm : ‖HC ι‖ = Real.sqrt (Fintype.card ι) :=
  clifford_norm C C_star C_square C_anticomm

theorem comm_norm : ‖HB ι * HC ι - HC ι * HB ι‖ = 2 * (Fintype.card ι : ℝ) :=
  commutator_norm B C (W ι) W_ne_zero B_norm C_norm CB_same BC_distinct BC_eigen

theorem denominator_pos [Nontrivial ι] : 0 < denominator ι := by
  rw [denominator, effective_one, strength_two, HC_norm]
  have h : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  positivity

theorem ratio_sqrt [Nontrivial ι] : ratio ι = Real.sqrt (Fintype.card ι) := by
  rw [ratio, div_eq_iff (denominator_pos (ι := ι)).ne', comm_norm,
    denominator, effective_one, strength_two, HC_norm, Nat.cast_one, one_mul]
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]

/-- Verified data of a finite instance. `BatteryOn` and `ChargerOn` are
literal matrix factorizations with identity on the unused sites. -/
structure Certificate (ι : Type) [LinearOrder ι] [Fintype ι] (n : ℕ) (g r : ℝ) : Prop where
  native_hermitian : ∀ i : ι, star (nativeB i) = nativeB i
  charge_hermitian : ∀ i : ι, star (C i) = C i
  extension : ∀ (i : ι) (x y : Basis ι),
    B i x y = if x.2 = y.2 then nativeB i x.1 y.1 else 0
  battery_local : ∀ i : ι, BatteryOn (bSupport i) (B i)
  charge_local : ∀ i : ι, ChargerOn (cSupport i) (C i)
  battery_distinct : Function.Injective (bSupport (ι := ι))
  charge_distinct : Function.Injective (cSupport (ι := ι))
  battery_size : ∀ i : ι, (bSupport i).card = n
  charge_size : ∀ i : ι, (cSupport i).card = 1
  battery_minimal : ∀ (i : ι) s, BatteryOn s (B i) → bSupport i ⊆ s
  charge_minimal : ∀ (i : ι) s, ChargerOn s (C i) → cSupport i ⊆ s
  local_strength : strength ι = g
  effective_locality : effective ι = 1
  charging_norm : ‖HC ι‖ = Real.sqrt n
  commutator : ‖HB ι * HC ι - HC ι * HB ι‖ = 2 * (n : ℝ)
  positive : 0 < denominator ι
  power_ratio : ratio ι = r

private theorem assemble [Nonempty ι] {n : ℕ} (card : Fintype.card ι = n)
    {g r : ℝ} (hg : strength ι = g) (hpos : 0 < denominator ι) (hr : ratio ι = r) :
    Certificate ι n g r where
  native_hermitian := nativeB_star
  charge_hermitian := C_star
  extension := B_is_extension
  battery_local := B_local
  charge_local := C_local
  battery_distinct := bSupport_injective
  charge_distinct := cSupport_injective
  battery_size := fun i => (bSupport_card i).trans card
  charge_size := cSupport_card
  battery_minimal := B_needs_sites
  charge_minimal := C_needs_site
  local_strength := hg
  effective_locality := effective_one
  charging_norm := by rw [HC_norm, card]
  commutator := by rw [comm_norm, card]
  positive := hpos
  power_ratio := hr

/-- A realizable instance for every locality at least two. -/
theorem family (n : ℕ) (hn : 2 ≤ n) : Certificate (Fin n) n 2 (Real.sqrt n) := by
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  apply assemble (Fintype.card_fin n) strength_two denominator_pos
  rw [ratio_sqrt, Fintype.card_fin]

private theorem singleton_cert [Unique ι] : Certificate ι 1 1 2 := by
  have hd : denominator ι = 1 := by
    rw [denominator, effective_one, strength_one, HC_norm, Fintype.card_unique]
    simp only [Nat.cast_one, Real.sqrt_one, one_mul]
  apply assemble Fintype.card_unique strength_one
  · rw [hd]
    exact zero_lt_one
  · rw [ratio, comm_norm, hd, Fintype.card_unique, Nat.cast_one, mul_one, div_one]

/-- With one qubit there are no pair sites and the local strength is one. -/
theorem singleton_family : Certificate (Fin 1) 1 1 2 := singleton_cert

/-- The normalized ratio of the explicit family dominates `√n` at every
positive locality, including the exceptional single-qubit case. -/
theorem lower_bound (n : ℕ) (hn : 0 < n) :
    0 < denominator (Fin n) ∧ Real.sqrt n ≤ ratio (Fin n) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h | h
  · subst n
    refine ⟨singleton_family.positive, ?_⟩
    rw [singleton_family.power_ratio, Nat.cast_one, Real.sqrt_one]
    exact one_le_two
  · have cert := family n (Nat.succ_le_of_lt h)
    exact ⟨cert.positive, cert.power_ratio.ge⟩

end Battery.Witness

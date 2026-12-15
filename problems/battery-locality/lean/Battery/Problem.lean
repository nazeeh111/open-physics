import Battery.Native
import Battery.Support
import Battery.Witness

/-!
# The supremum in the finite model

An instance supplies two indexed Hermitian families. Their index types and
the two registers may have any finite sizes. The battery load uses the supplied
supports and native norms. The effective charge locality is computed from the
matrices, including when two terms have the same or empty battery support.
-/

noncomputable section
open Finset
open scoped Matrix.L2OpNorm

namespace Battery.Qubit

variable {ι D J β : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
    [Fintype J] [Fintype β]

def load (U : J → Finset ι) (H : J → Native ι) (a : ι) : ℝ :=
  ∑ j, if a ∈ U j then ‖H j‖ else 0

def strength (U : J → Finset ι) (H : J → Native ι) : ℝ := sSup (Set.range (load U H))

def effective (C : β → Op ι D) : ℕ := univ.sup fun i => (active (C i)).card

def denominator (U : J → Finset ι) (H : J → Native ι) (C : β → Op ι D) : ℝ :=
  (effective C : ℝ) * strength U H * ‖∑ i, C i‖

def ratio (U : J → Finset ι) (H : J → Native ι) (C : β → Op ι D) : ℝ :=
  let B := extend D (∑ j, H j)
  let X := ∑ i, C i
  ‖B * X - X * B‖ / denominator U H C

theorem load_le (U : J → Finset ι) (H : J → Native ι) (a : ι) :
    (∑ j with a ∈ U j, ‖H j‖) ≤ strength U H := by
  rw [sum_filter]
  exact le_csSup (Set.finite_range (load U H)).bddAbove (Set.mem_range_self a)

omit [Fintype D] [DecidableEq D] in
theorem active_size (C : β → Op ι D) (i : β) : (active (C i)).card ≤ effective C :=
  Finset.le_sup (f := fun i => (active (C i)).card) (mem_univ i)

/-- A real number occurs as the ratio of an actual, finite, admissible system.
The index types are unconstrained, and support labels need not be distinct. -/
inductive Attains (k : ℕ) : ℝ → Prop where
  | instance_of {ι D J β : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
      [Nonempty D] [Fintype J] [Fintype β]
      (U : J → Finset ι) (H : J → Native ι) (C : β → Op ι D)
      (hk : ∀ j, (U j).card ≤ k)
      (hb : ∀ j, BatteryOn (U j) (extend D (H j)))
      (hh : ∀ j, IsSelfAdjoint (H j)) (hc : ∀ i, IsSelfAdjoint (C i))
      (hp : 0 < denominator U H C) : Attains k (ratio U H C)

/-- The supremum over positive-denominator instances at locality at most k. -/
def F (k : ℕ) : ℝ := sSup {r | Attains k r}

end Battery.Qubit

namespace Battery.Witness

variable {ι : Type} [Fintype ι] [LinearOrder ι]

theorem agree_active (i : ι) : Qubit.active (C i) = cSupport i := by
  apply Finset.Subset.antisymm
  · exact Qubit.active_le (C_local i)
  · exact C_needs_site i _ (Qubit.active_on (C i))

theorem agree_extend (i : ι) : Qubit.extend (Aux ι) (nativeB i) = B i := by
  ext x y
  rw [Qubit.extend_entry, B_is_extension]

theorem agree_denominator :
    Qubit.denominator (bSupport (ι := ι)) nativeB C = denominator ι := by
  have he : Qubit.effective (C (ι := ι)) = effective ι := by
    unfold Qubit.effective effective
    simp_rw [agree_active]
  rw [Qubit.denominator, he]
  rfl

theorem agree_ratio : Qubit.ratio (bSupport (ι := ι)) nativeB C = ratio ι := by
  simp only [Qubit.ratio, agree_denominator, map_sum, agree_extend]
  rfl

/-- The lower family belongs to the very same set being bounded above. -/
theorem attains {n k : ℕ} {g r : ℝ} (h : Certificate ι n g r) (hn : n ≤ k) :
    Qubit.Attains k r := by
  rw [← h.power_ratio, ← agree_ratio]
  refine Qubit.Attains.instance_of bSupport nativeB C ?_ ?_ h.native_hermitian
    h.charge_hermitian ?_
  · intro j
    exact (h.battery_size j).le.trans hn
  · intro j
    rw [agree_extend]
    exact h.battery_local j
  · rw [agree_denominator]
    exact h.positive

end Battery.Witness

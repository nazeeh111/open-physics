import Battery.Linear
import Battery.Result

/-!
# Reference bounds for the same supplied finite matrices

The commuting coefficient is 2. For a general battery of locality at
most k the elementary estimate has coefficient 2k. In particular the
value of the supremum at k = 1 is exactly 2, even when several supplied
battery terms use the same singleton.
-/

noncomputable section
open Finset Matrix
open scoped Matrix.L2OpNorm

namespace Battery.Qubit

variable {ι D J β : Type} [DecidableEq ι] [Fintype ι] [DecidableEq D] [Fintype D]
    [Fintype J] [Fintype β]

theorem comparison (U : J → Finset ι) (H : J → Native ι) (C : β → Op ι D) {k : ℕ}
    (hk : 1 ≤ k) (hsize : ∀ j, (U j).card ≤ k)
    (hb : ∀ j, BatteryOn (U j) (extend D (H j)))
    (hh : ∀ j, IsSelfAdjoint (H j)) (hp : 0 < denominator U H C) :
    ratio U H C ≤ 2 * k ∧ ratio U H C ≤ 2 * Fractional.factor k ∧
    ((∀ j l, Commute (H j) (H l)) → ratio U H C ≤ 2) := by
  let e := Matrix.toEuclideanCLM (n := Basis ι D) (𝕜 := ℂ)
  let B := fun j => e (extend D (H j))
  let V := fun i => e (C i)
  let Y := fun i => active (C i)
  let q := (effective C : ℝ)
  let g := strength U H
  have hn (X : Op ι D) : ‖e X‖ = ‖X‖ := rfl
  have hd : 0 < q * g := pos_of_mul_pos_left hp (norm_nonneg _)
  have hg : 0 < g := pos_of_mul_pos_right hd (Nat.cast_nonneg _)
  have hq : 0 < q := pos_of_mul_pos_left hd hg.le
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from hk)
  have hu : ∀ j, ((U j).card : ℝ) ≤ k := fun j => Nat.cast_le.mpr (hsize j)
  have hy : ∀ i, ((Y i).card : ℝ) ≤ q := fun i => Nat.cast_le.mpr (active_size C i)
  have hh' : ∀ j, IsSelfAdjoint (B j) := fun j => ((hh j).map (extend D)).map e
  have hs : ∀ a, (∑ j with a ∈ U j, ‖B j‖) ≤ g := by
    intro a
    refine le_trans (sum_le_sum fun j _ => ?_) (load_le U H a)
    exact (hn _).le.trans (extend_norm_le _)
  have hc : Positive.LocalCommute univ U B := by
    intro j _ l _ h
    exact ((hb j).charger.supported.commute (hb l) h).map e
  have hl : ∀ i j, Disjoint (Y i) (U j) → Commute (B j) (V i) :=
    fun i j h => (((active_on (C i)).supported.commute (hb j) h).symm).map e
  constructor
  · have h := linear_bound U B Y V hk' hq hg hu hy hh' hc hl hs
    dsimp only [B, V] at h
    simp only [← map_sum, ← map_mul, ← map_sub, hn] at h
    exact (div_le_iff₀ hp).mpr h
  constructor
  · have h := fractional_bound U B Y V (Nat.one_le_cast.mpr hk) hq hg hu hy hh' hc hl hs
    dsimp only [B, V] at h
    simp only [← map_sum, ← map_mul, ← map_sub, hn] at h
    exact (div_le_iff₀ hp).mpr h
  · intro hw
    have hcomm : ∀ j ∈ univ, ∀ l ∈ univ, Commute (B j) (B l) :=
      fun j _ l _ => ((hw j l).map (extend D)).map e
    have h := commuting_bound U univ B Y V hq hg hy hh' hcomm hl hs
    dsimp only [B, V] at h
    simp only [← map_sum, ← map_mul, ← map_sub, hn] at h
    rw [mul_assoc (2:ℝ) q g, mul_assoc (2:ℝ) (q*g)] at h
    exact (div_le_iff₀ hp).mpr h

theorem Attains.linear {k : ℕ} {r : ℝ} (h : Attains k r) (hk : 1 ≤ k) : r ≤ 2 * k := by
  cases h with
  | instance_of U H C hsize hb hh _ hp =>
    exact (comparison U H C hk hsize hb hh hp).1

theorem linear_upper {k : ℕ} (hk : 1 ≤ k) : F k ≤ 2 * k := by
  obtain ⟨r, hr, _⟩ := realizable hk
  exact csSup_le (s := {x | Attains k x}) ⟨r, hr⟩ fun _ h => Attains.linear h hk

theorem Attains.refined {k : ℕ} {r : ℝ} (h : Attains k r) (hk : 1 ≤ k) :
    r ≤ 2 * Fractional.factor k := by
  cases h with
  | instance_of U H C hsize hb hh _ hp =>
    exact (comparison U H C hk hsize hb hh hp).2.1

theorem refined_upper {k : ℕ} (hk : 1 ≤ k) :
    F k ≤ 2 * ((k : ℝ) - 1 + 1 / k) := by
  obtain ⟨r, hr, _⟩ := realizable hk
  exact csSup_le (s := {x | Attains k x}) ⟨r, hr⟩ fun _ h => Attains.refined h hk

theorem one : F 1 = 2 := by
  have h : 1 ≤ (1 : ℕ) := le_rfl
  exact le_antisymm (by simpa using linear_upper h) ((le_max_left _ _).trans (pointwise h).1)

theorem bounds {k : ℕ} (hk : 1 ≤ k) :
    max 2 (Real.sqrt k) ≤ F k ∧ F k ≤ min (2 * (k : ℝ)) (30720 * Real.sqrt k) :=
  ⟨(pointwise hk).1, le_min (linear_upper hk) (pointwise hk).2⟩

end Battery.Qubit

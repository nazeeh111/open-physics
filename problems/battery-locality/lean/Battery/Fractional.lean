import Battery.Greedy
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Order.Filter.Finite

/-!
# Large coordinates in a fractional matching

For the Füredi–Kahn–Seymour comparison we need an optimum with a zero
coordinate or a coordinate at least 1/k. We optimize a linear payoff on
the finite fractional matching polytope, then break ties by successively
maximizing coordinates. Perturbing in a null direction of the tight site
constraints proves the required extreme-point property.
-/

noncomputable section
open Finset Filter
open scoped Topology Classical

namespace Battery.Fractional

variable {J ι : Type*}

/-- The coordinate maximization argument also applies to a nonconvex compact set. -/
theorem peak (S : Finset J) (K : Set (J → ℝ)) (hc : IsCompact K) (hn : K.Nonempty) :
    ∃ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, y + z = x + x → ∀ j ∈ S, y j = x j := by
  induction S using Finset.induction_on generalizing K with
  | empty =>
    obtain ⟨x, hx⟩ := hn
    exact ⟨x, hx, fun _ _ _ _ _ j hj => (by simp at hj)⟩
  | @insert i S _ ih =>
    obtain ⟨w, hw, hmax⟩ := hc.exists_isMaxOn hn (continuous_apply i).continuousOn
    let F := K ∩ {v | v i = w i}
    have hF : IsCompact F := hc.inter_right (isClosed_eq (continuous_apply i) continuous_const)
    obtain ⟨x, hx, he⟩ := ih F hF ⟨w, hw, rfl⟩
    refine ⟨x, hx.1, ?_⟩
    intro y hy z hz ha j hj
    have h₁ : y i ≤ w i := hmax hy
    have h₂ : z i ≤ w i := hmax hz
    have h₃ : x i = w i := hx.2
    have h₄ : y i + z i = x i + x i := congrFun ha i
    have hyi : y i = w i := by linarith
    have hzi : z i = w i := by linarith
    rcases mem_insert.mp hj with hji | hj'
    · rw [hji, hyi, h₃]
    · exact he y ⟨hy, hyi⟩ z ⟨hz, hzi⟩ ha j hj'

def payoff (S : Finset J) (a x : J → ℝ) := ∑ j ∈ S, x j * a j

variable [DecidableEq ι]

def load (U : J → Finset ι) (S : Finset J) (i : ι) (x : J → ℝ) :=
  ∑ j ∈ S with i ∈ U j, x j

def feasible (U : J → Finset ι) (S : Finset J) : Set (J → ℝ) :=
  {x | x ∈ Set.Icc 0 1 ∧ ∀ i, load U S i x ≤ 1}

lemma continuous_load (U : J → Finset ι) (S : Finset J) (i : ι) :
    Continuous (load U S i) :=
  continuous_finset_sum _ fun j _ => continuous_apply j

lemma compact [Fintype J] (U : J → Finset ι) (S : Finset J) :
    IsCompact (feasible U S) := by
  change IsCompact (Set.Icc (0 : J → ℝ) 1 ∩ {x | ∀ i, load U S i x ≤ 1})
  refine isCompact_Icc.inter_right ?_
  rw [Set.setOf_forall]
  exact isClosed_iInter fun i => isClosed_le (continuous_load U S i) continuous_const

theorem maximize [Fintype J] (U : J → Finset ι) (S : Finset J) (a w : J → ℝ)
    (hw : w ∈ feasible U S) :
    ∃ x ∈ feasible U S, payoff S a w ≤ payoff S a x ∧
      ∀ y ∈ feasible U S, ∀ z ∈ feasible U S, y + z = x + x → ∀ j ∈ S, y j = x j := by
  have hc : Continuous (payoff S a) :=
    continuous_finset_sum _ fun j _ => (continuous_apply j).mul continuous_const
  obtain ⟨b, hb, hmax⟩ := (compact U S).exists_isMaxOn ⟨w, hw⟩ hc.continuousOn
  let K := feasible U S ∩ {x | payoff S a x = payoff S a b}
  have hK : IsCompact K := (compact U S).inter_right (isClosed_eq hc continuous_const)
  obtain ⟨x, hx, he⟩ := peak S K hK ⟨b, hb, rfl⟩
  have hx' : payoff S a x = payoff S a b := hx.2
  refine ⟨x, hx.1, (hmax hw).trans_eq hx'.symm, ?_⟩
  intro y hy z hz hsum
  have ht : payoff S a y + payoff S a z = payoff S a x + payoff S a x := by
    unfold payoff
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← add_mul, ← add_mul, show y j + z j = x j + x j from congrFun hsum j]
  have hy' : payoff S a y ≤ payoff S a b := hmax hy
  have hz' : payoff S a z ≤ payoff S a b := hmax hz
  have hey : payoff S a y = payoff S a b := by linarith
  have hez : payoff S a z = payoff S a b := by linarith
  exact he y ⟨hy, hey⟩ z ⟨hz, hez⟩ hsum

/-- Extend an arbitrary real direction on the remaining edges by zero. -/
def spread (S : Finset J) (d : S → ℝ) (j : J) : ℝ := if h : j ∈ S then d ⟨j,h⟩ else 0

def incidence (U : J → Finset ι) (S : Finset J) (T : Finset ι) :
    (S → ℝ) →ₗ[ℝ] (T → ℝ) where
  toFun d i := load U S i.val (spread S d)
  map_add' d e := by
    funext i
    simp only [load, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun j hj => by simp [spread, (mem_filter.mp hj).1]
  map_smul' t d := by
    funext i
    simp only [load, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun j hj => by simp [spread, (mem_filter.mp hj).1]

theorem null_direction (U : J → Finset ι) (S : Finset J) (T : Finset ι)
    (hlt : T.card < S.card) :
    ∃ d : J → ℝ, (∀ j ∉ S, d j = 0) ∧ (∀ i ∈ T, load U S i d = 0) ∧
      ∃ j ∈ S, d j ≠ 0 := by
  let f := incidence U S T
  have hn : ¬Function.Injective f := by
    intro h
    have hle := LinearMap.finrank_le_finrank_of_injective h
    simp only [Module.finrank_pi, Fintype.card_coe] at hle
    exact (not_le.mpr hlt) hle
  obtain ⟨a, b, he, hab⟩ := Function.not_injective_iff.mp hn
  have hf : f (a - b) = 0 := by rw [map_sub, he, sub_self]
  refine ⟨spread S (a - b), fun j hj => dif_neg hj, fun i hi => congrFun hf ⟨i, hi⟩, ?_⟩
  by_contra! hn'
  apply hab
  funext j
  have hz := hn' j j.property
  simpa [spread, j.property, sub_eq_zero] using hz

variable [Fintype J] [Fintype ι]

/-- Small steps in either sign preserve feasibility when the tight constraints
annihilate the direction and all moving coordinates are strictly internal. -/
theorem perturb {U : J → Finset ι} {S : Finset J} {x d : J → ℝ}
    (hx : x ∈ feasible U S) (hopen : ∀ j ∈ S, 0 < x j ∧ x j < 1)
    (hoff : ∀ j ∉ S, d j = 0)
    (ht : ∀ i, load U S i x = 1 → load U S i d = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, x + t • d ∈ feasible U S := by
  have ha : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, 0 ≤ x j + t * d j ∧ x j + t * d j ≤ 1 := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j ∈ S
    · have hf : Continuous (fun t : ℝ => x j + t * d j) := by fun_prop
      have he : Set.Icc (0 : ℝ) 1 ∈ 𝓝 (x j + 0 * d j) := by
        rw [zero_mul, add_zero]
        exact Icc_mem_nhds (hopen j hj).1 (hopen j hj).2
      exact (hf.tendsto 0).eventually he
    · exact Eventually.of_forall fun t => by
        rw [hoff j hj, mul_zero, add_zero]
        exact ⟨hx.1.1 j, hx.1.2 j⟩
  have hb : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, load U S i (x + t • d) ≤ 1 := by
    refine eventually_all.mpr fun i => ?_
    rcases (hx.2 i).eq_or_lt with he | hl
    · refine Eventually.of_forall fun t => ?_
      have e : load U S i (x + t • d) = load U S i x + t * load U S i d := by
        simp only [load, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, mul_sum]
      rw [e, he, ht i he, mul_zero, add_zero]
    · have hf : Continuous (fun t : ℝ => load U S i (x + t • d)) :=
        (continuous_load U S i).comp (continuous_const.add (continuous_id.smul continuous_const))
      have he : Set.Iio (1 : ℝ) ∈ 𝓝 (load U S i (x + (0 : ℝ) • d)) := by
        simpa using Iio_mem_nhds hl
      exact ((hf.tendsto 0).eventually he).mono fun t ht' => le_of_lt ht'
  filter_upwards [ha, hb] with t h₁ h₂
  exact ⟨⟨fun j => (h₁ j).1, fun j => (h₁ j).2⟩, h₂⟩

theorem large (U : J → Finset ι) (S : Finset J) (a w : J → ℝ)
    (hs : S.Nonempty) (hw : w ∈ feasible U S) {k : ℝ} (hk : 1 ≤ k)
    (hu : ∀ j, ((U j).card : ℝ) ≤ k) :
    ∃ x ∈ feasible U S, payoff S a w ≤ payoff S a x ∧
      ∃ i ∈ S, x i = 0 ∨ 1 ≤ k * x i := by
  obtain ⟨x, hx, hval, he⟩ := maximize U S a w hw
  refine ⟨x, hx, hval, ?_⟩
  by_contra! hn
  have hpos (j : J) : 0 ≤ x j := hx.1.1 j
  have hb : ∀ j ∈ S, 0 < x j ∧ x j < 1 := by
    intro j hj
    obtain ⟨h₁, h₂⟩ := hn j hj
    exact ⟨lt_of_le_of_ne (hpos j) (Ne.symm h₁),
      lt_of_le_of_lt (le_mul_of_one_le_left (hpos j) hk) h₂⟩
  let T := univ.filter fun i => load U S i x = 1
  have hc : (T.card : ℝ) < S.card := by
    calc
      _ = ∑ i ∈ T, load U S i x := by
        rw [sum_congr rfl (show ∀ i ∈ T, load U S i x = 1 from fun _ h => (mem_filter.mp h).2)]
        simp
      _ = ∑ j ∈ S, ∑ i ∈ T, if i ∈ U j then x j else 0 := by
        simp only [load, sum_filter]
        rw [sum_comm]
      _ < ∑ _j ∈ S, (1 : ℝ) := by
        refine sum_lt_sum_of_nonempty hs fun j hj => ?_
        rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
          ((Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (hu j)) (hpos j)) (hn j hj).2
      _ = S.card := by simp
  obtain ⟨d, hoff, ht, j, hj, hne⟩ := null_direction U S T (by exact_mod_cast hc)
  obtain ⟨δ, hd, hδ⟩ := Metric.eventually_nhds_iff.mp
    (perturb hx hb hoff (fun i h => ht i (mem_filter.mpr ⟨mem_univ i, h⟩)))
  have hy : x + (δ/2) • d ∈ feasible U S :=
    hδ (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hd)]; linarith)
  have hz : x + (-(δ/2)) • d ∈ feasible U S :=
    hδ (by rw [dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hd)]; linarith)
  have hu' := he _ hy _ hz (by rw [neg_smul]; abel) j hj
  change x j + δ/2 * d j = x j at hu'
  exact (mul_ne_zero (half_pos hd).ne' hne) (add_eq_left.mp hu')

end Battery.Fractional

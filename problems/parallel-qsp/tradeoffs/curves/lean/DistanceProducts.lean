import RobustLevels
import Mathlib.Order.Interval.Set.Infinite

/-!
# Distance products on the interval

Occurrences have separate labels. The partition map sends each occurrence
to its factor index. It may leave some indices unused.
-/

noncomputable section
namespace Lift
namespace Roots
open Set

variable {N I : Type*} {V : ℝ}
variable (a b : N → ℝ)

/-- The distance used in the common-height lift. -/
def radius (t : N) (z : (↥(Icc (-1 : ℝ) 1)) × (↥(Icc 0 V))) : ℝ :=
  Real.sqrt (((z.1 : ℝ) - a t)^2 + (b t)^2 + (z.2 : ℝ)^2)

theorem radius_continuous (t : N) : Continuous (radius (V := V) a b t) := by
  unfold radius
  exact Real.continuous_sqrt.comp
    (((((continuous_subtype_val.comp continuous_fst).sub continuous_const).pow 2).add
      continuous_const).add ((continuous_subtype_val.comp continuous_snd).pow 2))

theorem radius_nonneg (t : N) (z) : 0 ≤ radius (V := V) a b t z :=
  Real.sqrt_nonneg _

theorem radius_strict (x : Icc (-1 : ℝ) 1) (t : N) :
    StrictMono (fun y : Icc 0 V => radius a b t (x,y)) := by
  intro y z hyz
  apply Real.sqrt_lt_sqrt
  · positivity
  · have h : (y : ℝ) < (z : ℝ) := hyz
    exact add_lt_add_left (pow_lt_pow_left₀ h y.property.1 (by decide : (2:ℕ) ≠ 0)) _

/-- A product on a subset of the occurrence labels. -/
def batch (s : Finset N) (z : (↥(Icc (-1 : ℝ) 1)) × (↥(Icc 0 V))) : ℝ :=
  ∏ t ∈ s, radius a b t z

theorem batch_continuous (s : Finset N) : Continuous (batch (V := V) a b s) :=
  continuous_finset_prod s fun t _ => radius_continuous a b t

theorem batch_nonneg (s : Finset N) (z) : 0 ≤ batch (V := V) a b s z :=
  Finset.prod_nonneg fun t _ => radius_nonneg a b t z

theorem batch_mono (s : Finset N) (x : Icc (-1 : ℝ) 1) :
    Monotone (fun y : Icc 0 V => batch a b s (x,y)) :=
  fun _ _ h => Finset.prod_le_prod (fun t _ => radius_nonneg a b t _)
    (fun t _ => (radius_strict a b x t).monotone h)

/-- At the lower height one or more radii may vanish. Strict increase
is still valid since every radius at the higher height is positive. -/
theorem batch_strict {s : Finset N} (hs : s.Nonempty) (x : Icc (-1 : ℝ) 1) :
    StrictMono (fun y : Icc 0 V => batch a b s (x,y)) := by
  intro y z hyz
  have h (t : N) : radius a b t (x,y) < radius a b t (x,z) :=
    radius_strict a b x t hyz
  by_cases pos : ∀ t ∈ s, 0 < radius a b t (x,y)
  · exact Finset.prod_lt_prod_of_nonempty pos (fun t _ => h t) hs
  · simp only [not_forall, not_lt] at pos
    obtain ⟨t,ht,hzero⟩ := pos
    have h0 := le_antisymm hzero (radius_nonneg a b t (x,y))
    have hx : batch a b s (x,y) = 0 := Finset.prod_eq_zero ht h0
    change batch a b s (x,y) < batch a b s (x,z)
    rw [hx]
    exact Finset.prod_pos fun i _ => (radius_nonneg a b i (x,y)).trans_lt (h i)

variable [Fintype N]

theorem live_point (V : ℝ) [Fact (0 ≤ V)] :
    ∃ x, 0 < batch (V := V) a b Finset.univ (x, ⊥) := by
  have inf := Set.Icc_infinite (show (-1:ℝ) < 1 by norm_num)
  obtain ⟨x, hx, hn⟩ := (inf.diff (Set.finite_range a)).nonempty
  refine ⟨⟨x,hx⟩, Finset.prod_pos ?_⟩
  intro i _
  have hne : x - a i ≠ 0 := sub_ne_zero.mpr fun he => hn ⟨i,he.symm⟩
  apply Real.sqrt_pos.2
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hne) (sq_nonneg _)) (sq_nonneg _)

variable [Nonempty N] [DecidableEq I] (color : N → I)
variable (V : ℝ) [Fact (0 ≤ V)]

/-- The complete model for an indexed nonempty root list. -/
def problem : Model (↥(Icc (-1 : ℝ) 1)) (↥(Icc 0 V)) I where
  full := batch a b Finset.univ
  part i := batch a b (Finset.univ.filter fun t => color t = i)
  cf := batch_continuous a b _
  cg _ := batch_continuous a b _
  sf := batch_strict a b Finset.univ_nonempty
  mg _ := batch_mono a b _
  ng _ := batch_nonneg a b _
  live := live_point a b V

variable [Fintype I]

/-- The payoff is exactly the product of the factors for every test. -/
theorem partition (z) :
    (∏ i, (problem a b color V).part i z) = (problem a b color V).full z :=
  Finset.prod_fiberwise Finset.univ color (fun t => radius a b t z)

/-- No lower bound on the ceiling, root clearance, or group size is needed.
The companion maximum theorem gives both types of witness. -/
theorem formula :
    (⨆ u, (problem a b color V).cost u) =
      sSup ((problem a b color V).price ''
        Icc (problem a b color V).low (problem a b color V).high) := by
  letI : Nonempty (Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  exact (problem a b color V).level_formula

theorem witnesses :
    let P := problem a b color V
    ∃ p ∈ Icc P.low P.high, IsGreatest (P.price '' Icc P.low P.high) (P.price p) ∧
      (⨆ u, P.cost u) = P.price p ∧
      Continuous (P.cap p) ∧ P.cost (P.cap p) = P.price p ∧
      ∃ (w : (Icc (-1 : ℝ) 1) → (Icc 0 V)) (K : Finset (Icc (-1 : ℝ) 1)),
        K.card ≤ Fintype.card I ∧
        (∀ x, x ∉ K → w x = ⊥) ∧ P.cost w = P.price p := by
  letI : Nonempty (Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  exact (problem a b color V).level_max

end Roots
end Lift

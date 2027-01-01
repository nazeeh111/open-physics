import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A level formula and a finite lift for a continuum of choices

For arbitrary lifts (including discontinuous ones), optimize by taking a clipped
inverse of the full payoff. Compactness is used only on the horizontal domain
and on a finite product with a closed real interval. It is never used on the
space of lifts. The distinguished bottom element of the height order is zero.
-/

noncomputable section
open Set

namespace Lift
variable {X Y I : Type*}

/-- Supremum on the graph of a lift, without a continuity assumption on the lift. -/
def peak (f : X × Y → ℝ) (u : X → Y) : ℝ := ⨆ x, f (x, u x)

/-- The full payoff need not be defined by multiplying the factors.
The positivity witness excludes an identically vanishing bottom level. -/
structure Model (X Y I : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [LinearOrder Y] [OrderBot Y] where
  full : X × Y → ℝ
  part : I → X × Y → ℝ
  cf : Continuous full
  cg : ∀ i, Continuous (part i)
  sf : ∀ x, StrictMono (fun y => full (x, y))
  mg : ∀ i x, Monotone (fun y => part i (x, y))
  ng : ∀ i z, 0 ≤ part i z
  live : ∃ x, 0 < full (x, ⊥)

section Maxima
variable [TopologicalSpace X] [CompactSpace X] [Nonempty X] [TopologicalSpace Y]

theorem peak_attained {f : X × Y → ℝ} (cf : Continuous f)
    {u : X → Y} (cu : Continuous u) : ∃ x, peak f u = f (x, u x) := by
  let g : X → ℝ := fun x => f (x, u x)
  have cg : Continuous g := cf.comp (continuous_id.prodMk cu)
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty cg.continuousOn
  have h : IsGreatest (range g) (g x) := by
    refine ⟨⟨x, rfl⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact isMaxOn_univ_iff.mp hx y
  exact ⟨x, h.csSup_eq⟩

variable [LinearOrder Y] [OrderTop Y]

theorem point_le_peak {f : X × Y → ℝ} (cf : Continuous f)
    (mf : ∀ x, Monotone (fun y => f (x, y))) (u : X → Y) (x : X) :
    f (x, u x) ≤ peak f u := by
  have c : Continuous (fun x : X => f (x, ⊤)) :=
    cf.comp (continuous_id.prodMk continuous_const)
  obtain ⟨a, _, h⟩ := isCompact_univ.exists_isMaxOn univ_nonempty c.continuousOn
  refine le_ciSup (f := fun y => f (y, u y)) ⟨f (a, ⊤), ?_⟩ x
  rintro _ ⟨y, rfl⟩
  exact (mf y le_top).trans (isMaxOn_univ_iff.mp h y)

theorem peak_mono {f : X × Y → ℝ} (cf : Continuous f)
    (mf : ∀ x, Monotone (fun y => f (x, y))) {u v : X → Y} (h : u ≤ v) :
    peak f u ≤ peak f v :=
  ciSup_le fun x => (mf x (h x)).trans (point_le_peak cf mf v x)
end Maxima

namespace Model
variable [TopologicalSpace X] [TopologicalSpace Y] [LinearOrder Y] [OrderBot Y]
variable (P : Model X Y I)

def low : ℝ := peak P.full (fun _ => ⊥)

def cost [Fintype I] (u : X → Y) : ℝ :=
  (∏ i, peak (P.part i) u) / peak P.full u

theorem full_mono (x : X) : Monotone (fun y => P.full (x, y)) :=
  (P.sf x).monotone

variable [OrderTop Y]

def high : ℝ := peak P.full (fun _ => ⊤)

def target (p : ℝ) (x : X) : ℝ :=
  max (P.full (x, ⊥)) (min (P.full (x, ⊤)) p)

section Inversion
variable [PreconnectedSpace Y]

theorem invert (p : ℝ) (x : X) : ∃ y, P.full (x, y) = P.target p x := by
  have c : Continuous (fun y : Y => P.full (x, y)) :=
    P.cf.comp (continuous_const.prodMk continuous_id)
  apply (intermediate_value_univ ⊥ ⊤ c) (a := P.target p x)
  exact
    ⟨le_max_left _ _, max_le (P.full_mono x bot_le) (min_le_left _ _)⟩

/-- The inverse is extended below the admissible levels by clipping at the bottom. -/
def cap (p : ℝ) (x : X) : Y := Classical.choose (P.invert p x)

theorem cap_eq (p : ℝ) (x : X) : P.full (x, P.cap p x) = P.target p x :=
  Classical.choose_spec (P.invert p x)

/-- The inverse depends continuously on both the level and the location.
Each order comparison with a fixed height is an open inequality of real values. -/
theorem cap_joint [OrderTopology Y] : Continuous (fun z : ℝ × X => P.cap z.1 z.2) := by
  have c (a : Y) : Continuous (fun z : ℝ × X => P.full (z.2, a)) :=
    P.cf.comp (continuous_snd.prodMk continuous_const)
  have ct : Continuous (fun z : ℝ × X => P.target z.1 z.2) :=
    (c ⊥).max ((c ⊤).min continuous_fst)
  have l (z : ℝ × X) (a : Y) : P.full (z.2, a) < P.target z.1 z.2 ↔ a < P.cap z.1 z.2 := by
    rw [← P.cap_eq]
    exact (P.sf z.2).lt_iff_lt
  have r (z : ℝ × X) (a : Y) : P.target z.1 z.2 < P.full (z.2, a) ↔ P.cap z.1 z.2 < a := by
    rw [← P.cap_eq]
    exact (P.sf z.2).lt_iff_lt
  refine continuous_iff_continuousAt.mpr fun z => tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    exact ((isOpen_lt (c a) ct).eventually_mem ((l z a).mpr ha)).mono fun w hw =>
      (l w a).mp hw
  · intro a ha
    exact ((isOpen_lt ct (c a)).eventually_mem ((r z a).mpr ha)).mono fun w hw =>
      (r w a).mp hw

theorem cap_continuous [OrderTopology Y] (p : ℝ) : Continuous (P.cap p) :=
  P.cap_joint.comp (continuous_const.prodMk continuous_id)
end Inversion

variable [CompactSpace X] [Nonempty X]

theorem low_pos : 0 < P.low := by
  obtain ⟨x, hx⟩ := P.live
  exact hx.trans_le (point_le_peak P.cf P.full_mono (fun _ => ⊥) x)

theorem in_levels (u : X → Y) : peak P.full u ∈ Icc P.low P.high :=
  ⟨peak_mono P.cf P.full_mono (fun _ => bot_le), peak_mono P.cf P.full_mono (fun _ => le_top)⟩

theorem peak_pos (u : X → Y) : 0 < peak P.full u :=
  P.low_pos.trans_le (P.in_levels u).1

theorem part_nonneg (u : X → Y) (i : I) : 0 ≤ peak (P.part i) u := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact (P.ng i (x, u x)).trans (point_le_peak (P.cg i) (P.mg i) u x)

variable [PreconnectedSpace Y]

/-- At every point the inverse is the greatest feasible height. -/
theorem cap_iff {p : ℝ} (hp : P.low ≤ p) (x : X) (y : Y) :
    y ≤ P.cap p x ↔ P.full (x, y) ≤ p := by
  have h : P.full (x, ⊥) ≤ p :=
    (point_le_peak P.cf P.full_mono (fun _ => ⊥) x).trans hp
  rw [← (P.sf x).le_iff_le]
  change P.full (x, y) ≤ P.full (x, P.cap p x) ↔ _
  rw [P.cap_eq, target, max_eq_right (le_min (P.full_mono x bot_le) h),
    le_min_iff, and_iff_right (P.full_mono x le_top)]

theorem cap_peak {p : ℝ} (hp : p ∈ Icc P.low P.high) : peak P.full (P.cap p) = p := by
  apply le_antisymm
  · exact ciSup_le fun x => (P.cap_iff hp.1 x _).mp le_rfl
  · obtain ⟨x, hx⟩ := peak_attained P.cf (u := fun _ => ⊤) continuous_const
    have hx' : p ≤ P.full (x, ⊤) := hp.2.trans_eq hx
    apply le_trans _ (point_le_peak P.cf P.full_mono (P.cap p) x)
    rw [P.cap_eq, target, min_eq_right hx']
    exact le_max_right _ _

theorem lift_le_cap (u : X → Y) : u ≤ P.cap (peak P.full u) :=
  fun x => (P.cap_iff (P.in_levels u).1 x _).mpr (point_le_peak P.cf P.full_mono u x)

variable [Fintype I]

/-- The right side of the level formula at a specified price. -/
def price (p : ℝ) : ℝ := (∏ i, peak (P.part i) (P.cap p)) / p

theorem cost_cap {p : ℝ} (hp : p ∈ Icc P.low P.high) : P.cost (P.cap p) = P.price p := by
  rw [cost, P.cap_peak hp]
  rfl

theorem dominate (u : X → Y) : P.cost u ≤ P.price (peak P.full u) := by
  unfold cost price
  exact div_le_div_of_nonneg_right
    (Finset.prod_le_prod (fun i _ => P.part_nonneg u i)
      (fun i _ => peak_mono (P.cg i) (P.mg i) (P.lift_le_cap u))) (P.peak_pos u).le

/-- Evaluations at one point per factor. This objective has only finitely many
independent location variables, even if the domain of a lift is infinite. -/
def sample (p : ℝ) (s : I → X) : ℝ :=
  (∏ i, P.part i (s i, P.cap p (s i))) / p

theorem sample_le {p : ℝ} (hp : p ∈ Icc P.low P.high) (s : I → X)
    {u : X → Y} (hu : u ≤ P.cap p) (hs : ∀ i, u (s i) = P.cap p (s i)) :
    P.sample p s ≤ P.cost u := by
  have h : peak P.full u ≤ p := (peak_mono P.cf P.full_mono hu).trans_eq (P.cap_peak hp)
  refine div_le_div₀ (Finset.prod_nonneg fun i _ => P.part_nonneg u i) ?_ (P.peak_pos u) h
  refine Finset.prod_le_prod (fun i _ => P.ng i _) ?_
  intro i _
  rw [← hs i]
  exact point_le_peak (P.cg i) (P.mg i) u (s i)

variable [OrderTopology Y]

theorem price_sample (p : ℝ) : ∃ s, P.price p = P.sample p s := by
  have h (i : I) := peak_attained (P.cg i) (P.cap_continuous p)
  choose s hs using h
  refine ⟨s, ?_⟩
  unfold price sample
  simp_rw [hs]

theorem sample_continuous :
    Continuous (fun z : (Icc P.low P.high) × (I → X) => P.sample z.1 z.2) := by
  have cp : Continuous (fun z : (Icc P.low P.high) × (I → X) => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have cs (i : I) : Continuous (fun z : (Icc P.low P.high) × (I → X) => z.2 i) :=
    (continuous_apply i).comp continuous_snd
  have cm (i : I) : Continuous (fun z : (Icc P.low P.high) × (I → X) =>
      P.part i (z.2 i, P.cap z.1 (z.2 i))) :=
    (P.cg i).comp ((cs i).prodMk (P.cap_joint.comp (cp.prodMk (cs i))))
  exact (continuous_finset_prod Finset.univ (fun i _ => cm i)).div cp
    (fun z => (P.low_pos.trans_le z.1.property.1).ne')

theorem global_sample : ∃ p ∈ Icc P.low P.high, ∃ s, ∀ u, P.cost u ≤ P.sample p s := by
  letI : Nonempty (Icc P.low P.high) := ⟨⟨_, P.in_levels (fun _ => ⊥)⟩⟩
  obtain ⟨⟨p,s⟩, _, h⟩ :=
    isCompact_univ.exists_isMaxOn univ_nonempty P.sample_continuous.continuousOn
  refine ⟨p, p.property, s, fun u => ?_⟩
  obtain ⟨t, ht⟩ := P.price_sample (peak P.full u)
  exact (P.dominate u).trans (ht.trans_le
    (isMaxOn_univ_iff.mp h (⟨_, P.in_levels u⟩, t)))

omit [OrderTopology Y] in
/-- A sparse lift retains exactly the sampled heights on the image of the
selector. Outside this finite set its height is bottom. -/
theorem keep_samples {p : ℝ} (hp : p ∈ Icc P.low P.high) (s : I → X) :
    ∃ (w : X → Y) (K : Finset X), K.card ≤ Fintype.card I ∧
      (∀ x, x ∉ K → w x = ⊥) ∧ P.sample p s ≤ P.cost w := by
  classical
  let K := Finset.univ.image s
  let w := fun x => if x ∈ K then P.cap p x else ⊥
  refine ⟨w, K, Finset.card_image_le, ?_, P.sample_le hp s ?_ ?_⟩
  · exact fun x hx => if_neg hx
  · intro x
    unfold w
    split
    · exact le_rfl
    · exact bot_le
  · intro i
    exact if_pos (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

/-- The same price maximizes the level objective, realizes the unrestricted
supremum with a continuous lift and admits a witness with at most k sites.
No regularity or attainment is assumed for the competing lifts. -/
theorem level_max :
    ∃ p ∈ Icc P.low P.high, IsGreatest (P.price '' Icc P.low P.high) (P.price p) ∧
      (⨆ u, P.cost u) = P.price p ∧
      Continuous (P.cap p) ∧ P.cost (P.cap p) = P.price p ∧
      ∃ (w : X → Y) (K : Finset X), K.card ≤ Fintype.card I ∧
        (∀ x, x ∉ K → w x = ⊥) ∧ P.cost w = P.price p := by
  obtain ⟨p, hp, s, h⟩ := P.global_sample
  have hc : P.sample p s ≤ P.price p :=
    (P.sample_le hp s le_rfl (fun _ => rfl)).trans_eq (P.cost_cap hp)
  have bound (u : X → Y) : P.cost u ≤ P.price p := (h u).trans hc
  have best : IsGreatest (range P.cost) (P.price p) := by
    refine ⟨⟨P.cap p, P.cost_cap hp⟩, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact bound u
  refine ⟨p,hp,⟨⟨p,hp,rfl⟩, ?_⟩,best.csSup_eq,P.cap_continuous p,P.cost_cap hp,?_⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact (P.cost_cap hq).symm.trans_le (bound (P.cap q))
  · obtain ⟨w,K,hK,hw,hs⟩ := P.keep_samples hp s
    exact ⟨w,K,hK,hw,le_antisymm (bound w)
      ((P.cost_cap hp).symm.trans_le ((h (P.cap p)).trans hs))⟩

theorem level_formula :
    (⨆ u, P.cost u) = sSup (P.price '' Icc P.low P.high) := by
  obtain ⟨p, _, hg, hsup, _⟩ := P.level_max
  exact hsup.trans hg.csSup_eq.symm

end Model
end Lift

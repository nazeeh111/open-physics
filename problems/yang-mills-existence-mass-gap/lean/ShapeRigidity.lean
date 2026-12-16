import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
The infinitary order argument in the one-box theorem.
The variable x is the displacement of a transverse side from 1.
The functions are the real restrictions of limiting analytic functions.
Compactness of the transfer traces and passage to these functions are
analytic inputs. The last lemma checks the magnetic congruences.
-/
noncomputable section
namespace ShapeRigidity
open Filter Set
open scoped Topology

def Faster (f g : ℝ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ x in 𝓝[>] (0 : ℝ), |g x| ≤ c * |f x|

def OrderAtZero (f : ℝ → ℝ) (m : ℕ) : Prop :=
  ∃ u : ℝ → ℝ, ContinuousAt u 0 ∧ u 0 ≠ 0 ∧
    ∀ᶠ x in 𝓝 (0 : ℝ), f x = x ^ m * u x

theorem power {f g : ℝ → ℝ} (cf : ContinuousAt f 0) (hf : f 0 = 0)
    {a : ℝ} (ha : 0 < a)
    (h : ∀ᶠ x in 𝓝[>] (0 : ℝ), |g x| ≤ |f x| ^ (1+a)) :
    Faster f g := by
  intro c hc
  have lim : Tendsto (fun x => |f x| ^ a) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have l := (cf.abs.rpow_const (p:=a) (Or.inr ha.le)).tendsto
    simpa [hf, Real.zero_rpow ha.ne'] using l
  filter_upwards [h, (lim.eventually (gt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds]
    with x hx hl
  rw [add_comm, Real.rpow_add_of_nonneg (abs_nonneg _) ha.le zero_le_one,
    Real.rpow_one] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (le_of_lt hl) (abs_nonneg _))

theorem exists_order {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (h : ¬∀ᶠ x in 𝓝 (0 : ℝ), f x = 0) : ∃ m, OrderAtZero f m := by
  obtain ⟨m,u,hu,hu0,he⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h
  refine ⟨m,u,hu.continuousAt,hu0,?_⟩
  simpa only [sub_zero, smul_eq_mul] using he

theorem transfer_zero {f g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0)
    (h : Faster f g) (hf : ∀ᶠ x in 𝓝 (0 : ℝ), f x = 0) :
    ∀ᶠ x in 𝓝 (0 : ℝ), g x = 0 := by
  have he : ∀ᶠ x in 𝓝[>] (0 : ℝ), g x = 0 := by
    filter_upwards [h 1 zero_lt_one, hf.filter_mono nhdsWithin_le_nhds] with x hx hx0
    simpa [hx0] using hx
  apply hg.frequently_zero_iff_eventually_zero.mp
  exact he.frequently.filter_mono (nhdsWithin_mono _ (fun _ hz => ne_of_gt hz))

theorem strictly_higher {f g : ℝ → ℝ} {m n : ℕ}
    (hf : OrderAtZero f m) (hg : OrderAtZero g n) (h : Faster f g) : m < n := by
  obtain ⟨u,hu,hu0,hfu⟩ := hf
  obtain ⟨v,hv,hv0,hgv⟩ := hg
  by_contra hn
  have hnm := le_of_not_gt hn
  let c := |v 0| / (2 * |u 0|)
  have hc : 0 < c := div_pos (abs_pos.mpr hv0)
    (mul_pos (by norm_num) (abs_pos.mpr hu0))
  have hle : |v 0| ≤ c * |u 0| := by
    apply le_of_tendsto_of_tendsto
      (hv.abs.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
      ((hu.abs.tendsto.const_mul c).mono_left nhdsWithin_le_nhds)
    filter_upwards [h c hc,hfu.filter_mono nhdsWithin_le_nhds,
      hgv.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
      (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds]
      with x hx he he' hx0 hx1
    have xp : 0 < x := hx0
    have xe : x ≤ 1 := le_of_lt hx1
    have p : x ^ m ≤ x ^ n := pow_le_pow_of_le_one xp.le xe hnm
    rw [he, he', abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos xp] at hx
    apply le_of_mul_le_mul_left _ (pow_pos xp n)
    calc
      _ ≤ c * (x ^ m * |u x|) := hx
      _ ≤ c * (x ^ n * |u x|) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right p (abs_nonneg _)) hc.le
      _ = _ := by ring
  have heq : c * |u 0| = |v 0| / 2 := by
    dsimp [c]
    field_simp
    ring
  linarith only [hle,heq,abs_pos.mpr hv0]

/-- One cannot fit arbitrarily long strict increases below a finite order. -/
theorem chain {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hf : ∀ i, AnalyticAt ℝ (F i) 0)
    (hg : AnalyticAt ℝ g 0)
    (hs : ∀ i, Faster (F i) (F (i+1))) (ht : ∀ i, Faster (F i) g) :
    ∀ᶠ x in 𝓝 (0 : ℝ), g x = 0 := by
  by_contra h
  obtain ⟨n,ho⟩ := exists_order hg h
  have hne (i : ℕ) : ¬∀ᶠ x in 𝓝 (0 : ℝ), F i x = 0 :=
    fun hh => h (transfer_zero hg (ht i) hh)
  choose k hk using fun i => exists_order (hf i) (hne i)
  have low (i : ℕ) : i ≤ k i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih
        (strictly_higher (hk j) (hk (j+1)) (hs j)))
  exact (not_lt_of_ge (low n)) (strictly_higher (hk n) ho (ht n))

theorem propagation {U : Set ℝ} (hU : IsPreconnected U) (h0 : (0:ℝ) ∈ U)
    {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hf : ∀ i, AnalyticAt ℝ (F i) 0)
    (hg : AnalyticOnNhd ℝ g U) (hz : ∀ i, F i 0 = 0)
    (hs : ∀ i, ∃ a : ℝ, 0 < a ∧ ∀ᶠ x in 𝓝[>] (0:ℝ),
        |F (i+1) x| ≤ |F i x| ^ (1+a))
    (ht : ∀ i, ∃ a : ℝ, 0 < a ∧ ∀ᶠ x in 𝓝[>] (0:ℝ), |g x| ≤ |F i x| ^ (1+a)) :
    EqOn g 0 U := by
  apply hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU h0
  apply chain hf (hg 0 h0)
  · intro i
    obtain ⟨a,ha,h⟩ := hs i
    exact power (hf i).continuousAt (hz i) ha h
  · intro i
    obtain ⟨a,ha,h⟩ := ht i
    exact power (hf i).continuousAt (hz i) ha h

/-- Sector counts and the three twist comparisons imply divisibility by eight. -/
theorem eight (d a b c f n₁ n₂ n₃ : ℤ)
    (h₁ : a = d - 2*n₁ - 4*n₂ - 2*n₃)
    (h₂ : b = d - 4*n₁ - 4*n₂)
    (h₃ : c = d - 6*n₁ - 2*n₃)
    (ht : 8 ∣ f) (hs : 8 ∣ f-a) (hv : 8 ∣ c-b) : 8 ∣ d := by
  obtain ⟨x,hx⟩ := ht
  obtain ⟨y,hy⟩ := hs
  obtain ⟨z,hz⟩ := hv
  exact ⟨x-y-z+n₂, by linarith⟩

#print axioms power
#print axioms exists_order
#print axioms transfer_zero
#print axioms strictly_higher
#print axioms chain
#print axioms propagation
#print axioms eight
end ShapeRigidity

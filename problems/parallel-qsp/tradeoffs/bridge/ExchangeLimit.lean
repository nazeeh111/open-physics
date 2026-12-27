import ManyBins
import PeakRate
import Cost

/-! Pass from generic object lists to the actual polynomial.
The vertical perturbation adapts the argument of PQSP.Closure in the
pinned companion project to an arbitrary number of cells. -/
noncomputable section
open Finset PQSP PQSP.Exchange Filter Topology Polynomial
namespace Tradeoffs.Exchange
variable {ι : Type} [Fintype ι] {k q : ℕ}

def combinedRate (k q : ℕ) := min (rate k q) (peakRate k q)

lemma combined_nonneg (k : ℕ) (hq : 1 ≤ q) : 0 ≤ combinedRate k q :=
  le_min (by unfold rate; positivity) (peakRate_pos k hq).le

def Controls (c : ι → Fin k) (K : ℝ) (z : ι → ℂ) :=
  ∀ x : Fin k → UnitSegment, ∃ t : UnitSegment,
    (∏ i, values z (cell c i) (x i)) ≤ K * values z univ t

lemma controls_closed (c : ι → Fin k) (K : ℝ) : IsClosed {z | Controls c K z} := by
  unfold Controls
  rw [Set.setOf_forall]
  refine isClosed_iInter fun x => ?_
  let S := {p : (ι → ℂ) × UnitSegment |
    (∏ i, values p.1 (cell c i) (x i)) ≤ K * values p.1 univ p.2}
  have hs : IsClosed S := by
    refine isClosed_le ?_ ?_
    · exact continuous_finset_prod _ fun i _ =>
        values_cont (cell c i) continuous_fst (continuous_const (y := (x i:ℝ)))
    · exact continuous_const.mul (values_cont univ continuous_fst
        (continuous_subtype_val.comp continuous_snd))
  convert isClosedMap_fst_of_compactSpace S hs using 1
  ext z
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨(z,t),ht,rfl⟩
  · rintro ⟨⟨p,t⟩,hp,rfl⟩
    exact ⟨t,hp⟩

lemma all_closed (k q : ℕ) :
    IsClosed {z : ι → ℂ | ∃ c : ι → Fin k, Full c q ∧ Controls c (combinedRate k q) z} := by
  rw [Set.setOf_exists]
  refine isClosed_iUnion_of_finite fun c => ?_
  by_cases h : Full c q
  · simpa only [h,true_and] using controls_closed c (combinedRate k q)
  · simp [h]

private lemma avoid (a b : ℝ) (ha : a ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), b+t*a ≠ 0 := by
  by_cases hb : b = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hb,zero_add]
    exact mul_ne_zero (ne_of_gt ht) ha
  · have h : Continuous (fun t : ℝ => b+t*a) :=
      continuous_const.add (continuous_id.mul continuous_const)
    exact (h.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually_ne (by simpa using hb)


theorem all_lists (hk : 2 ≤ k) (hq : 1 ≤ q) (hn : Fintype.card ι = k*q)
    (z : ι → ℂ) :
    ∃ c : ι → Fin k, Full c q ∧ Controls c (combinedRate k q) z := by
  classical
  let w (i : ι) : ℝ := ((Fintype.equivFin ι i).val:ℝ)+1
  have hw : Function.Injective w := by
    intro i j hij
    apply (Fintype.equivFin ι).injective
    apply Fin.ext
    exact Nat.cast_injective (add_right_cancel hij : ((Fintype.equivFin ι i).val:ℝ) =
      (Fintype.equivFin ι j).val)
  let u (t : ℝ) (i : ι) : ℂ := z i + ((t*w i:ℝ):ℂ)*Complex.I
  have im (t : ℝ) (i : ι) : (u t i).im = (z i).im + t*w i := by simp [u]
  have hu : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hci : Continuous (fun t => u t i) :=
      continuous_const.add ((Complex.continuous_ofReal.comp
        (continuous_id.mul continuous_const)).mul continuous_const)
    simpa [u] using (hci.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have him : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ (univ : Finset ι), (u t i).im ≠ 0 := by
    refine (Finset.eventually_all _).mpr fun i _ => ?_
    simp_rw [im]
    exact avoid _ _ (by unfold w; positivity)
  have hd : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ (univ : Finset ι), ∀ j ∈ (univ : Finset ι),
      u t i = u t j → i = j := by
    refine (Finset.eventually_all _).mpr fun i _ => (Finset.eventually_all _).mpr fun j _ => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    filter_upwards [avoid (w i-w j) ((z i).im-(z j).im)
      (sub_ne_zero.mpr (fun he => hij (hw he)))] with t ht
    intro eq
    have e := congrArg Complex.im eq
    rw [im,im] at e
    exact (ht (by linarith)).elim
  apply (all_closed (ι:=ι) k q).mem_of_tendsto hu
  filter_upwards [him,hd] with t h1 h2
  have inj : Function.Injective (u t) := fun {i j} he =>
    h2 i (mem_univ _) j (mem_univ _) he
  obtain ⟨c,hf,hs⟩ := stable_exists inj hn
  refine ⟨c,hf,fun x => ?_⟩
  obtain ⟨r,hr,hp⟩ := peak (u t)
  have hg : ∀ i, ((u t) i).im ≠ 0 := fun i => h1 _ (mem_univ i)
  refine ⟨⟨r,abs_le.mp hr⟩,?_⟩
  rcases le_total (rate k q) (peakRate k q) with hh|hh
  · rw [combinedRate,min_eq_left hh]
    exact on_generic hk hq hn inj hg hf hs (row_nonneg _ _ _) hp
      (fun i => (x i:ℝ)) (fun i => abs_le.mpr (x i).property)
  · rw [combinedRate,min_eq_right hh]
    exact local_on_generic (by omega : 0 < k) hq hn inj hg hf hs (row_nonneg _ _ _) hp
      (fun i => (x i:ℝ)) (fun i => abs_le.mpr (x i).property)

end Tradeoffs.Exchange

namespace Tradeoffs
open Tradeoffs.Exchange

/-- The minimum of the two exchange rates, allowing repeated roots. -/
theorem combined_upper (k q : ℕ) (hk : 2 ≤ k) (hq : 1 ≤ q)
    (P : ℝ[X]) (hdeg : P.natDegree = 2*(k*q))
    (hp : ∀ x, 0 ≤ P.eval x) (h1 : ∀ x : ℝ, |x| ≤ 1 → P.eval x ≤ 1) :
    combinedRate k q ∈ feasible k q P := by
  obtain ⟨b,hb,z,hz⟩ := objects fundamental (k*q) P hdeg hp
  obtain ⟨c,hc,good⟩ := all_lists hk hq (Fintype.card_fin (k*q)) z
  let i₀ : Fin k := ⟨0,by omega⟩
  let scale := fun j : Fin k => if j = i₀ then b else (1:ℝ)
  have hs (j) : 0 ≤ scale j := by unfold scale; split <;> first | exact hb | norm_num
  have he : ∏ j, scale j = b := by simp [scale]
  let F (j : Fin k) := piece z (Exchange.cell c j) (scale j)
  have eval (x : Fin k → ℝ) :
      ∏ j, ‖(F j).eval (x j:ℂ)‖ = b * ∏ j, values z (Exchange.cell c j) (x j) := by
    unfold F
    simp_rw [piece_value _ _ (hs _)]
    rw [prod_mul_distrib, he]
  refine ⟨F,fun j => (piece_degree _ _ _).trans_eq (hc j),?_,?_⟩
  · intro x
    rw [prod_pow,eval (fun _ => x),hz]
    unfold values Exchange.cell
    rw [prod_fiberwise univ c (fun i => ‖(x:ℂ)-z i‖)]
  · intro x hx
    rw [eval]
    obtain ⟨t,ht⟩ := good (fun i => ⟨x i,abs_le.mp (hx i)⟩)
    have hv := h1 t (abs_le.mpr t.property)
    rw [hz] at hv
    refine (mul_le_mul_of_nonneg_left ht hb).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (combined_nonneg k hq)
      (by nlinarith)

/-- An improved explicit upper bound on the real worst value. -/
theorem worst_combined (k q : ℕ) (hk : 2 ≤ k) (hq : 1 ≤ q) :
    W k q ≤ combinedRate k q := by
  unfold W
  obtain ⟨P,hd,hp,h1,hn,_⟩ := balanced_lower k q hk hq
  apply csSup_le
  · exact ⟨_,P,⟨hd,hp,h1,-1,by norm_num,hn⟩,rfl⟩
  · rintro c ⟨R,h,rfl⟩
    have low : BddBelow (feasible k q R) := by
      refine ⟨0,?_⟩
      rintro r ⟨F,_,_,h⟩
      exact le_trans (by positivity) (h (fun _ => 0) (by simp))
    exact csInf_le low (combined_upper k q hk hq R h.1 h.2.1 h.2.2.1)

/-- A quadratic cost per additional thread, allowing repeated roots. -/
theorem exchange_upper (k q : ℕ) (hk : 2 ≤ k) (hq : 1 ≤ q)
    (P : ℝ[X]) (hdeg : P.natDegree = 2*(k*q))
    (hp : ∀ x, 0 ≤ P.eval x) (h1 : ∀ x : ℝ, |x| ≤ 1 → P.eval x ≤ 1) :
    (12288*(q:ℝ)^2)^(k-1) ∈ feasible k q P := by
  obtain ⟨F,hd,he,h⟩ := combined_upper k q hk hq P hdeg hp h1
  exact ⟨F,hd,he,fun x hx => (h x hx).trans (min_le_left _ _)⟩

/-- An improved explicit upper bound on the real worst value. -/
theorem worst_upper (k q : ℕ) (hk : 2 ≤ k) (hq : 1 ≤ q) :
    W k q ≤ (12288*(q:ℝ)^2)^(k-1) := by
  exact (worst_combined k q hk hq).trans (min_le_left _ _)

/-- Exact dependence of the improved power on k, with a logarithmic factor. -/
theorem worst_peak (k q : ℕ) (hk : 2 ≤ k) (hq : 1 ≤ q) :
    W k q ≤ (16*Real.exp 1)^k * (192*(q:ℝ)*(1+Real.log (1+q)))^(k-1) *
      Real.exp (2*(((k+1)^2/8 : ℕ):ℝ)*Real.log q/k) :=
  (worst_combined k q hk hq).trans (min_le_right _ _)

end Tradeoffs

#print axioms Tradeoffs.combined_upper
#print axioms Tradeoffs.worst_peak
#print axioms Tradeoffs.exchange_upper
#print axioms Tradeoffs.worst_upper

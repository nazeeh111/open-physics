import Profiles
import Scalar

/-!
# Comparing the canonical lists

Every case reduces to a single interval of positive differences,
or to its complement. The grid inequality handles the interval that
starts after a nonempty prefix.
-/

noncomputable section
namespace Alignment

variable {k a b c d t : ℕ} {S : ℝ}

theorem short_block (_hk : 0 < k) (ha : a ≤ b) (hb : b ≤ k)
    (hS : (b:ℝ)-a ≤ S) :
    ((b:ℝ)-a)*(1-((b:ℝ)-a)/k) ≤ E k S := by
  have v : ((b-a:ℕ):ℝ) ≤ S := by rw [Nat.cast_sub ha]; exact hS
  have w := gain_le S (by omega : b-a ≤ k)
  rw [gain, min_eq_left v, factor, Nat.cast_sub ha] at w
  exact w

theorem short_factor (hk : 0 < k) (ha : a ≤ b) (hb : b ≤ k) :
    0 ≤ 1-((b:ℝ)-a)/k := by
  have w := factor_nonneg hk (by omega : b-a ≤ k)
  rw [factor, Nat.cast_sub ha] at w
  exact w

theorem long_block (hk : 0 < k) (ht : (t:ℝ) ≤ S)
    (hb : S < b) (hbk : b ≤ k) :
    ((b:ℝ)-t)*(S/b-(S-t)/k) ≤ E k S := by
  have tb := indices ht hb
  have h : S ≤ ((b-t:ℕ):ℝ)+t := by
    rw [Nat.cast_sub tb.le, sub_add_cancel]
    exact hb.le
  have w := interval_grid hk (by omega : 0 < b-t) ht h (by omega)
  rw [interval, Nat.cast_sub tb.le, sub_add_cancel] at w
  exact w

theorem step_ordered (hk : 0 < k) (ha : a ≤ b) (hb : b ≤ k) (hS : (b:ℝ) ≤ S) :
    D k (step k S b) (step k S a) ≤ E k S := by
  have K : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have H : (a:ℝ) ≤ b := by exact_mod_cast ha
  have L : (b:ℝ)-a ≤ S := (sub_le_self _ (Nat.cast_nonneg _)).trans hS
  have v := div_le_div_of_nonneg_right (sub_le_sub_left H S) K
  refine le_trans ?_ (short_block hk ha hb L)
  refine block_bound ha hb (short_factor hk ha hb) ?_ ?_ ?_
  · intro i hi
    unfold step mark
    rw [if_pos hi,if_pos (hi.trans_le ha)]
    exact add_le_add_left v _
  · intro i ia ib
    unfold step mark
    rw [if_neg (not_lt.mpr ia),if_pos ib]
    apply le_of_eq
    ring
  · intro i bi _
    unfold step mark
    rw [if_neg (not_lt.mpr bi),if_neg (not_lt.mpr (ha.trans bi))]
    exact add_le_add_left v _

theorem terrace_bounds (ha : (a:ℝ) ≤ S) (hb : S < b) (i : ℕ) :
    0 ≤ terrace S a b i ∧ terrace S a b i ≤ 1 := by
  unfold terrace
  split
  · exact ⟨zero_le_one,le_rfl⟩
  split
  · exact ⟨level_nonneg ha hb,level_le_one ha hb⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem terrace_step (hk : 0 < k) (ht : (t:ℝ) ≤ S)
    (ha : (a:ℝ) ≤ S) (hb : S < b) (hbk : b ≤ k) :
    D k (terrace S a b) (step k S t) ≤ E k S := by
  have tb := indices ht hb
  have ab := indices ha hb
  have d0 := div_nonneg (sub_nonneg.mpr ht) (Nat.cast_nonneg k)
  have left : ∀ i < t, terrace S a b i ≤ step k S t i := by
    intro i hi
    unfold step mark
    rw [if_pos hi]
    exact (terrace_bounds ha hb i).2.trans (le_add_of_nonneg_right d0)
  rcases le_or_gt a t with at'|ta
  · have w := level_average ha hb
    have v : (S-t)/k ≤ S/b := by
      have s0 := (Nat.cast_nonneg _).trans ht
      have B := lt_of_le_of_lt s0 hb
      exact (div_le_div_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg t))
        (Nat.cast_nonneg k)).trans
        (div_le_div_of_nonneg_left s0 B (by exact_mod_cast hbk))
    refine le_trans ?_ (long_block hk ht hb hbk)
    refine block_bound tb.le hbk (sub_nonneg.mpr v) left ?_ ?_
    · intro i ti ib
      unfold terrace step mark
      rw [if_neg (not_lt.mpr (at'.trans ti)),if_pos ib,if_neg (not_lt.mpr ti),zero_add]
      exact sub_le_sub_right w _
    · intro i bi _
      unfold terrace step mark
      rw [if_neg (not_lt.mpr (ab.le.trans bi)),if_neg (not_lt.mpr bi),
        if_neg (not_lt.mpr (tb.le.trans bi)),zero_add]
      exact d0
  rcases le_total (level S a b) ((S-t)/k) with lo|hi
  · have sa : (a:ℝ)-t ≤ S := (sub_le_self _ (Nat.cast_nonneg _)).trans ha
    have ak := ab.le.trans hbk
    refine le_trans ?_ (short_block hk ta.le ak sa)
    refine block_bound ta.le ak (short_factor hk ta.le ak) left ?_ ?_
    · intro i ti ia
      unfold terrace step mark
      rw [if_pos ia,if_neg (not_lt.mpr ti),zero_add]
      exact sub_le_sub_left (div_le_div_of_nonneg_right (sub_le_sub_right ha _)
        (Nat.cast_nonneg k)) _
    · intro i ai _
      unfold terrace step mark
      rw [if_neg (not_lt.mpr ai),if_neg (not_lt.mpr (ta.le.trans ai)),zero_add]
      split
      · exact lo
      · exact d0
  · rw [D_swap ((terrace_sum ha hb hbk).trans (step_sum hk S (tb.le.trans hbk)).symm)]
    have K : (0:ℝ) < k := Nat.cast_pos.mpr hk
    have B : (0:ℝ) < b := lt_of_le_of_lt ((Nat.cast_nonneg _).trans ht) hb
    have v := mul_le_mul_of_nonneg_left ((div_le_one B).mpr hb.le) (Nat.cast_nonneg t)
    have u : (k:ℝ)*((S-t)/k) = S-t := by field_simp
    refine le_trans ?_ (long_block hk ht hb hbk)
    have bound : ((k:ℝ)-((b:ℝ)-t))*((S-t)/k) ≤ ((b:ℝ)-t)*(S/b-(S-t)/k) := by
      have w : (b:ℝ)*(S/b) = S := by field_simp
      linarith only [u,v,w]
    refine le_trans ?_ bound
    refine complement_bound tb.le hbk d0 ?_ ?_
    · intro i _
      unfold step mark
      by_cases ti : i < t
      · rw [if_pos ti]
        unfold terrace
        rw [if_pos (ti.trans ta)]
        linarith
      · rw [if_neg ti,zero_add]
        exact sub_le_self _ (terrace_bounds ha hb i).1
    · intro i ti ib
      unfold step mark terrace
      rw [if_neg (not_lt.mpr ti),zero_add,if_pos ib]
      split
      · exact hi.trans (level_le_one ha hb)
      · exact hi

theorem terrace_ordered (hk : 0 < k)
    (ha : (a:ℝ) ≤ S) (hb : S < b) (hbk : b ≤ k)
    (hc : (c:ℝ) ≤ S) (hd : S < d) (hdk : d ≤ k) (ac : a ≤ c) :
    D k (terrace S a b) (terrace S c d) ≤ E k S := by
  have ab := indices ha hb
  have cb := indices hc hb
  have cd := indices hc hd
  have left : ∀ i < c, terrace S a b i ≤ terrace S c d i := by
    intro i hi
    have e : terrace S c d i = 1 := if_pos hi
    rw [e]
    exact (terrace_bounds ha hb i).2
  have right : ∀ i, b ≤ i → i < k → terrace S a b i ≤ terrace S c d i := by
    intro i bi _
    have e : terrace S a b i = 0 := by
      unfold terrace
      rw [if_neg (not_lt.mpr (ab.le.trans bi)),if_neg (not_lt.mpr bi)]
    rw [e]
    exact (terrace_bounds hc hd i).1
  rcases le_or_gt b d with bd|db
  · have v : (S-c)/k ≤ S/b := by
      have s0 := (Nat.cast_nonneg _).trans hc
      have B := lt_of_le_of_lt s0 hb
      exact (div_le_div_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg c))
        (Nat.cast_nonneg k)).trans
        (div_le_div_of_nonneg_left s0 B (by exact_mod_cast hbk))
    refine le_trans ?_ (long_block hk hc hb hbk)
    refine block_bound cb.le hbk (sub_nonneg.mpr v) left ?_ right
    intro i ci ib
    unfold terrace
    rw [if_neg (not_lt.mpr (ac.trans ci)),if_pos ib,if_neg (not_lt.mpr ci),
      if_pos (ib.trans_le bd)]
    exact sub_le_sub (level_average ha hb) (level_lower hc hd hdk)
  rcases le_total (level S c d) (level S a b) with hi|lo
  · rw [D_swap ((terrace_sum ha hb hbk).trans (terrace_sum hc hd hdk).symm)]
    have v : (c:ℝ)-a ≤ S := (sub_le_self _ (Nat.cast_nonneg _)).trans hc
    have ck := cd.le.trans hdk
    refine le_trans ?_ (short_block hk ac ck v)
    refine block_bound ac ck (short_factor hk ac ck) ?_ ?_ ?_
    · intro i ia
      unfold terrace
      rw [if_pos ia,if_pos (ia.trans_le ac)]
    · intro i ai ic
      unfold terrace
      rw [if_pos ic,if_neg (not_lt.mpr ai),if_pos (ic.trans cb)]
      exact sub_le_sub_left ((div_le_div_of_nonneg_right (sub_le_sub_right hc _)
        (Nat.cast_nonneg k)).trans (level_lower ha hb hbk)) _
    · intro i ci _
      by_cases id : i < d
      · unfold terrace
        rw [if_neg (not_lt.mpr ci),if_neg (not_lt.mpr (ac.trans ci)),if_pos id,
          if_pos (id.trans db)]
        exact hi
      · have e : terrace S c d i = 0 := by unfold terrace; rw [if_neg (not_lt.mpr ci),if_neg id]
        rw [e]
        exact (terrace_bounds ha hb i).1
  · have S0 := (Nat.cast_nonneg _).trans ha
    have B := lt_of_le_of_lt S0 hb
    have v : ((b:ℝ)-d)*(S/b) ≤ S * factor k d := by
      have u := div_le_div_of_nonneg_left S0 B (by exact_mod_cast hbk : (b:ℝ) ≤ k)
      have a' := mul_le_mul_of_nonneg_left u (Nat.cast_nonneg d)
      have b' : (b:ℝ)*(S/b) = S := by field_simp
      unfold factor
      have c' : S*((d:ℝ)/k) = d*(S/k) := by ring
      linarith only [a',b',c']
    have e := gain_le S hdk
    rw [gain,min_eq_right hd.le] at e
    refine le_trans ?_ (v.trans e)
    refine block_bound db.le hbk (div_nonneg S0 B.le) ?_ ?_ right
    · intro i id
      rcases lt_or_ge i c with ic|ci
      · exact left i ic
      · unfold terrace
        rw [if_neg (not_lt.mpr ci),if_neg (not_lt.mpr (ac.trans ci)),if_pos id,
          if_pos (id.trans db)]
        exact lo
    · intro i di ib
      have ci := cd.le.trans di
      unfold terrace
      rw [if_neg (not_lt.mpr ci),if_neg (not_lt.mpr (ac.trans ci)),if_pos ib,
        if_neg (not_lt.mpr di),sub_zero]
      exact level_average ha hb

theorem canonical_bound (hk : 0 < k) {f g : ℕ → ℝ}
    (hf : Canonical k S f) (hg : Canonical k S g) : D k f g ≤ E k S := by
  have swap := D_swap ((canonical_sum hk hf).trans (canonical_sum hk hg).symm)
  rcases hf with ⟨a,ak,ha,rfl⟩ | ⟨a,b,ha,hb,bk,rfl⟩ <;>
    rcases hg with ⟨c,ck,hc,rfl⟩ | ⟨c,d,hc,hd,dk,rfl⟩
  · rcases le_total c a with ca|ac
    · exact step_ordered hk ca ak ha
    · rw [swap]
      exact step_ordered hk ac ck hc
  · rw [swap]
    exact terrace_step hk ha hc hd dk
  · exact terrace_step hk hc ha hb bk
  · rcases le_total a c with ac|ca
    · exact terrace_ordered hk ha hb bk hc hd dk ac
    · rw [swap]
      exact terrace_ordered hk hc hd dk ha hb bk ca

end Alignment

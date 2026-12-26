import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Positive finite sums for the binary testing remainder. Only
thresholds strictly between zero and one are sampled, and equality
with a threshold contributes zero. -/
noncomputable section
namespace CQC.Testing
open Filter Topology Finset

def remLog (a : ℝ) := (-Real.log (1-a^2) - a^2)/2

theorem rem_mono {a b : ℝ} (h : a^2 ≤ b^2) (hb : b^2 < 1) : remLog a ≤ remLog b := by
  have ha := sub_pos.mpr (h.trans_lt hb)
  have hb' := sub_pos.mpr hb
  have hl := Real.log_le_sub_one_of_pos (div_pos hb' ha)
  rw [Real.log_div hb'.ne' ha.ne'] at hl
  have hm : (1-b^2)/(1-a^2)-1 ≤ a^2-b^2 := by
    rw [sub_le_iff_le_add,div_le_iff₀ ha]
    linarith only [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr h)]
  unfold remLog
  linarith only [hl,hm]

theorem rem_zero : remLog 0 = 0 := by simp [remLog]

theorem rem_cont {a : ℝ} (ha : a^2 < 1) : ContinuousAt remLog a := by
  have h : ContinuousAt (fun t : ℝ => 1-t^2) a := by fun_prop
  exact ((h.log (sub_pos.mpr ha).ne').neg.sub (continuousAt_id.pow 2)).div_const _

def mesh (n k : ℕ) := (k:ℝ)/((n:ℝ)+1)

def weight (n k : ℕ) := remLog (mesh n (k+1)) - remLog (mesh n k)

def stairs (n : ℕ) (t : ℝ) :=
  ∑ k ∈ range n, if mesh n (k+1) < t then weight n k else 0

theorem mesh_pos (n k : ℕ) : 0 < mesh n (k+1) := by unfold mesh; positivity

theorem mesh_mono (n : ℕ) {j k : ℕ} (h : j ≤ k) : mesh n j ≤ mesh n k :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem mesh_lt {n k : ℕ} (hk : k ∈ range n) : mesh n (k+1) < 1 := by
  rw [mesh,div_lt_one (by positivity : 0 < (n:ℝ)+1)]
  exact_mod_cast Nat.succ_lt_succ (mem_range.mp hk)

theorem weight_nonneg {n k : ℕ} (h : k ∈ range n) : 0 ≤ weight n k := by
  have ha : 0 ≤ mesh n k := by unfold mesh; positivity
  have hb := mesh_pos n k
  exact sub_nonneg.mpr (rem_mono (pow_le_pow_left₀ ha (mesh_mono n k.le_succ) 2)
    (by nlinarith only [hb,mesh_lt h]))

theorem partial_steps {t : ℝ} (ht : 0 ≤ t) (n j : ℕ) :
    ∃ m ≤ j, mesh n m ≤ t ∧ (m = j ∨ t ≤ mesh n (m+1)) ∧
      (∑ k ∈ range j, if mesh n (k+1) < t then weight n k else 0) = remLog (mesh n m) := by
  induction j with
  | zero =>
    exact ⟨0,le_rfl,by simpa [mesh] using ht,.inl rfl,by simp [mesh,rem_zero]⟩
  | succ j ih =>
    obtain ⟨m,hm,h1,h2,h3⟩ := ih
    rw [sum_range_succ,h3]
    by_cases h : mesh n (j+1) < t
    · have e : m = j := h2.resolve_right (fun a =>
        (not_le.mpr h) (a.trans (mesh_mono n (Nat.succ_le_succ hm))))
      subst m
      exact ⟨j+1,le_rfl,h.le,.inl rfl,by rw [if_pos h,weight,add_sub_cancel]⟩
    refine ⟨m,hm.trans j.le_succ,h1,.inr ?_,by rw [if_neg h,add_zero]⟩
    exact h2.elim (fun e => by rw [e]; exact le_of_not_gt h) id

theorem steps_spec {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (n : ℕ) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ t ∧ t - 1/((n:ℝ)+1) ≤ a ∧ stairs n t = remLog a := by
  obtain ⟨m,_,h1,h2,h3⟩ := partial_steps ht n n
  refine ⟨mesh n m,by unfold mesh; positivity,h1,?_,h3⟩
  have he : t ≤ mesh n (m+1) := h2.elim (fun e => by
    rw [e,mesh,Nat.cast_add,Nat.cast_one,div_self (by positivity : (n:ℝ)+1 ≠ 0)]
    exact ht') id
  rw [mesh,Nat.cast_add,Nat.cast_one,add_div] at he
  exact sub_le_iff_le_add.mpr he

theorem stairs_bounds {t : ℝ} (ht : t^2 < 1) (n : ℕ) :
    0 ≤ stairs n |t| ∧ stairs n |t| ≤ remLog t := by
  have hb : |t| ≤ 1 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  obtain ⟨a,ha,hb',_,he⟩ := steps_spec (abs_nonneg t) hb n
  rw [he]
  have h1 : a^2 ≤ t^2 := by simpa using pow_le_pow_left₀ ha hb' 2
  exact ⟨rem_zero.symm.trans_le (rem_mono (by simp [sq_nonneg]) (h1.trans_lt ht)),
    rem_mono h1 ht⟩

theorem stairs_limit {t : ℝ} (ht : t^2 < 1) :
    Tendsto (fun n => stairs n |t|) atTop (𝓝 (remLog t)) := by
  have hb : |t| ≤ 1 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  choose a _ hu hl he using steps_spec (abs_nonneg t) hb
  have hh : Tendsto a atTop (𝓝 |t|) := by
    have h1 : Tendsto (fun n : ℕ => |t|-1/((n:ℝ)+1)) atTop (𝓝 |t|) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := |t|)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds hl hu
  simp_rw [he]
  have e : remLog |t| = remLog t := by rw [remLog,remLog,sq_abs]
  rw [← e]
  exact (rem_cont (by rwa [sq_abs] : |t|^2 < 1)).tendsto.comp hh

end CQC.Testing

import CQC.Holevo
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Continuity of the finite information expressions, including zero
spectral weights and empty columns. Spectra and joint tables are inputs.
This module does not assume a positive lower bound on a nonzero mass. -/
noncomputable section
namespace CQC.Cover.Boundary
open CQC.Entropy Finset Filter Topology

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

theorem entropy_continuous : Continuous (fun p : ι → ℝ => entropy p) := by
  unfold entropy
  refine Continuous.neg (continuous_finset_sum _ ?_)
  intro i _
  exact Real.continuous_mul_log.comp (continuous_apply i)

theorem bits_continuous : Continuous (fun p : ι → ℝ => bits p) := by
  exact entropy_continuous.div_const _

theorem information_continuous :
    Continuous (fun p : ι → ι' → ℝ => mutualBits p) := by
  have a : Continuous (fun p : ι → ι' → ℝ => firstMarg p) := by
    unfold firstMarg
    fun_prop
  have b : Continuous (fun p : ι → ι' → ℝ => secondMarg p) := by
    unfold secondMarg
    fun_prop
  exact (((entropy_continuous.comp a).add (entropy_continuous.comp b)).sub
    (continuous_finset_sum _ (fun i _ => entropy_continuous.comp (continuous_apply i)))).div_const _

/-- The part of the conditional second moment from a binary column. -/
def column (u v : ℝ) := (u-v)^2 / (u+v)

theorem empty : column 0 0 = 0 := by simp [column]

theorem bounds {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ column u v ∧ column u v ≤ u+v := by
  unfold column
  refine ⟨by positivity, ?_⟩
  rcases (add_nonneg hu hv).eq_or_lt with h|h
  · rw [← h, div_zero]
  · apply (div_le_iff₀ h).mpr
    nlinarith [mul_nonneg hu hv]

theorem column_limit {u v : ℕ → ℝ} {a b : ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (ha : Tendsto u atTop (𝓝 a)) (hb : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun i => column (u i) (v i)) atTop (𝓝 (column a b)) := by
  by_cases h : a+b = 0
  · have he : column a b = 0 := by simp [column, h]
    have lim : Tendsto (fun i => u i + v i) atTop (𝓝 0) := h ▸ ha.add hb
    rw [he]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun i => (bounds (hu i) (hv i)).1) (fun i => (bounds (hu i) (hv i)).2)
  · exact ((ha.sub hb).pow 2).div (ha.add hb) h

abbrev Table := Fin 2 → Fin 3 → ℝ

def mean (p : Table) := ∑ i, (p 0 i - p 1 i)

def variance (p : Table) := (∑ i, column (p 0 i) (p 1 i)) - (mean p)^2

theorem variance_limit {p : ℕ → Table} {q : Table}
    (hp : ∀ n i j, 0 ≤ p n i j) (h : Tendsto p atTop (𝓝 q)) :
    Tendsto (fun i => variance (p i)) atTop (𝓝 (variance q)) := by
  have e : Continuous mean := by unfold mean; fun_prop
  refine Tendsto.sub (tendsto_finset_sum _ ?_) ((e.continuousAt.tendsto.comp h).pow 2)
  intro j _
  have a : ∀ i, Tendsto (fun n => p n i j) atTop (𝓝 (q i j)) := by
    intro i
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j
  exact column_limit (fun n => hp n 0 j) (fun n => hp n 1 j) (a 0) (a 1)

def gap (joint : Fin 6 → ℝ) (a : Fin 2 → ℝ) (b : Fin 3 → ℝ) (p q : Table) :=
  bits a + bits b - bits joint - mutualBits p - mutualBits q

theorem gap_limit {j : ℕ → Fin 6 → ℝ} {a : ℕ → Fin 2 → ℝ} {b : ℕ → Fin 3 → ℝ}
    {p q : ℕ → Table} {J : Fin 6 → ℝ} {A : Fin 2 → ℝ} {B : Fin 3 → ℝ} {P Q : Table}
    (hj : Tendsto j atTop (𝓝 J)) (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hp : Tendsto p atTop (𝓝 P)) (hq : Tendsto q atTop (𝓝 Q)) :
    Tendsto (fun i => gap (j i) (a i) (b i) (p i) (q i)) atTop (𝓝 (gap J A B P Q)) :=
  ((((bits_continuous.continuousAt.tendsto.comp ha).add
       (bits_continuous.continuousAt.tendsto.comp hb)).sub
       (bits_continuous.continuousAt.tendsto.comp hj)).sub
       (information_continuous.continuousAt.tendsto.comp hp)).sub
       (information_continuous.continuousAt.tendsto.comp hq)

theorem pass_estimate {j : ℕ → Fin 6 → ℝ} {a : ℕ → Fin 2 → ℝ} {b : ℕ → Fin 3 → ℝ}
    {p q : ℕ → Table} {J : Fin 6 → ℝ} {A : Fin 2 → ℝ} {B : Fin 3 → ℝ} {P Q : Table}
    (hj : Tendsto j atTop (𝓝 J)) (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hp : Tendsto p atTop (𝓝 P)) (hq : Tendsto q atTop (𝓝 Q))
    (pp : ∀ n i k, 0 ≤ p n i k) (pq : ∀ n i k, 0 ≤ q n i k)
    (r s : ℝ)
    (h : ∀ n, r * variance (p n) + s * variance (q n) ≤ gap (j n) (a n) (b n) (p n) (q n)) :
    r * variance P + s * variance Q ≤ gap J A B P Q :=
  le_of_tendsto_of_tendsto'
    (((variance_limit pp hp).const_mul r).add ((variance_limit pq hq).const_mul s))
    (gap_limit hj ha hb hp hq) h

theorem bit_form {j : Fin 6 → ℝ} {a : Fin 2 → ℝ} {b : Fin 3 → ℝ} {p q : Table}
    (h : 0 ≤ Real.log 2 * gap j a b p q) :
    mutualBits p + mutualBits q ≤ bits a + bits b - bits j := by
  have h0 := nonneg_of_mul_nonneg_right h (Real.log_pos (by norm_num : (1:ℝ) < 2))
  unfold gap at h0
  linarith

end CQC.Cover.Boundary

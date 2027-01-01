import Cloning.SignedLimits
import Cloning.TriangleBound

/-!
# From the channel game to accepted tuples

Here p is four times a score. Mixed states are sums of pure columns,
and a unit vector is already a single-column pure state. Consequently,
to bound all channel strategies by p/4 is equivalent, for p positive,
to bounding the addition of the four accepted vectors by p in squared
norm for every finite reversible response. This formulation allows
the two qubits of each response to be coupled.
-/

namespace Cloning.SignedGame
noncomputable section
open Matrix Cloning.Game Cloning.SignedLimits
open scoped RealInnerProductSpace ComplexOrder

section Matrix

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

abbrev Space (I : Type*) := EuclideanSpace ℂ I

def act (M : Mat I) : Space I →ₗ[ℝ] Space I :=
  (toEuclideanLin M).restrictScalars ℝ

omit [DecidableEq I] in
theorem realPart (x y : Space I) :
    ⟪x,y⟫ = (inner (𝕜 := ℂ) x y).re := by
  rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two]
  exact (re_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two
    (𝕜 := ℂ) x y).symm

theorem projects {P : Mat I} (hp : projection P) : Joint.Projection (act P) := by
  constructor
  · intro x
    change toEuclideanLin P (toEuclideanLin P x) = toEuclideanLin P x
    simp only [toEuclideanLin_apply,Equiv.apply_symm_apply,mulVec_mulVec,hp.2]
  · intro x y
    rw [realPart,realPart]
    change (inner (𝕜 := ℂ) (toEuclideanLin P x) y).re =
      (inner (𝕜 := ℂ) x (toEuclideanLin P y)).re
    rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
      piLp_equiv_toEuclideanLin_apply,piLp_equiv_toEuclideanLin_apply,
      dotProduct_comm,star_mulVec,← dotProduct_mulVec,hp.1,dotProduct_comm]

def column (Q : Matrix I J ℂ) (i : J) : Space I :=
  (WithLp.equiv 2 (I → ℂ)).symm (fun j => Q j i)

theorem columns (Q : Matrix I J ℂ) (M : Mat I) :
    avg (Q * Qᴴ) M = ∑ i, ⟪column Q i,act M (column Q i)⟫ := by
  rw [avg,Matrix.trace_mul_cycle',Matrix.trace,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [realPart]
  change _ = (inner (𝕜 := ℂ) (column Q i) (toEuclideanLin M (column Q i))).re
  rw [EuclideanSpace.inner_eq_star_dotProduct,piLp_equiv_toEuclideanLin_apply,dotProduct_comm]
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    dotProduct,Matrix.mulVec,column,Equiv.apply_symm_apply,Pi.star_apply]

theorem decompose {d : Mat I} (hd : density d) :
    ∃ v : I → Space I, (∑ i, ‖v i‖^2) = 1 ∧ ∀ M : Mat I,
      avg d M = ∑ i, ⟪v i,act M (v i)⟫ := by
  obtain ⟨L,hL⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp
    (show d.PosSemidef from hd.1)
  have h (M : Mat I) : avg d M = ∑ i, ⟪column Lᴴ i,act M (column Lᴴ i)⟫ := by
    simpa only [conjTranspose_conjTranspose,← hL] using columns Lᴴ M
  refine ⟨column Lᴴ,?_,h⟩
  have a (x : Space I) : act 1 x = x := by
    change toEuclideanLin 1 x = x
    rw [toEuclideanLin_apply,one_mulVec,Equiv.symm_apply_apply]
  simpa only [a,real_inner_self_eq_norm_sq,avg,one_mul,hd.2,Complex.one_re]
    using (h 1).symm

theorem pure (x : Space I) (unit : ‖x‖ = 1) :
    ∃ d : Mat I, density d ∧ ∀ M : Mat I, avg d M = ⟪x,act M x⟫ := by
  let Q : Matrix I Unit ℂ := fun i _ => x i
  refine ⟨Q * Qᴴ,⟨Matrix.posSemidef_self_mul_conjTranspose Q,?_⟩,?_⟩
  · have h : (Q * Qᴴ).trace = inner (𝕜 := ℂ) x x := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [Matrix.trace,Q,dotProduct,Matrix.mul_apply]
    rw [h,inner_self_eq_norm_sq_to_K,unit]
    norm_num
  · intro M
    rw [columns]
    simp only [Fintype.sum_unique]
    rfl

end Matrix

section Responses

variable {n m : ℕ} {A : X → Mat (Player n)} {B : X → Mat (Player m)}
    {p : ℝ}

def questions (A : X → Mat (Player n)) (B : X → Mat (Player m)) (x : X) :
    Space (World n m) →ₗ[ℝ] Space (World n m) := act (event A B x)

theorem tests (ha : ∀ x, reversible (A x)) (hb : ∀ x, reversible (B x)) :
    Tests (questions A B) := fun x => projects (event_projection ha hb x)

theorem scoreSum (d : Mat (World n m)) (A : X → Mat (Player n))
    (B : X → Mat (Player m)) : 4*score d A B = ∑ x, avg d (event A B x) := by
  simp only [score,event_value]
  ring

theorem stateIff (ha : ∀ x, reversible (A x)) (hb : ∀ x, reversible (B x)) :
    StateCap (questions A B) p ↔
      ∀ d : Mat (World n m), density d → 4*score d A B ≤ p := by
  have q (x : X) (u : Space (World n m)) :
      ⟪u,act (event A B x) u⟫ = ‖questions A B x u‖^2 := (tests ha hb x).pyth u
  constructor
  · intro cap d hd
    obtain ⟨v,one,rep⟩ := decompose hd
    rw [scoreSum]
    simp only [rep,q]
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun i _ => cap (v i)).trans (by rw [← Finset.mul_sum,one,mul_one])
  · intro h u
    by_cases hz : ‖u‖ = 0
    · rw [norm_eq_zero.mp hz]
      simp
    let t := ‖u‖
    let v := t⁻¹ • u
    have pt : 0 < t := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have hv : ‖v‖ = 1 := by
      unfold v
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pt)]
      exact inv_mul_cancel₀ pt.ne'
    have he : t • v = u := smul_inv_smul₀ pt.ne' u
    obtain ⟨d,hd,rep⟩ := pure v hv
    have b := h d hd
    rw [scoreSum] at b
    simp only [rep,q] at b
    have a (x : X) : ‖questions A B x u‖^2 = t^2 * ‖questions A B x v‖^2 := by
      calc
        _ = ‖questions A B x (t • v)‖^2 := by rw [he]
        _ = _ := by rw [map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    simp only [a,← Finset.mul_sum]
    rw [mul_comm p]
    exact mul_le_mul_of_nonneg_left b (sq_nonneg t)

end Responses

/-- The universal tuple bound includes every finite pair of private dimensions. -/
def Eligible (p : ℝ) : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m →
    ∀ (A : X → Mat (Player n)) (B : X → Mat (Player m)),
      (∀ x, reversible (A x)) → (∀ x, reversible (B x)) → TupleCap (questions A B) p

theorem transfer {p : ℝ} (hp : 0 < p) :
    Eligible p ↔ sSup cptpAttainable ≤ p/4 := by
  rw [cptpScores]
  constructor
  · intro h
    obtain ⟨s,hs⟩ := root_exists
    apply csSup_le ⟨_,Circuit.achievable hs⟩
    rintro _ ⟨n,m,hn,hm,d,A,B,hd,ha,hb,rfl⟩
    have b := (caps (tests ha hb) hp).mpr (h n m hn hm A B ha hb)
    linarith only [(stateIff ha hb).mp b d hd]
  · intro high n m hn hm A B ha hb
    apply (caps (tests ha hb) hp).mp
    apply (stateIff ha hb).mpr
    intro d hd
    have mem : score d A B ∈ attainable := ⟨n,m,hn,hm,d,A,B,hd,ha,hb,rfl⟩
    have bd : BddAbove attainable := ⟨originalUpper,fun _ h => original_bound h⟩
    linarith only [le_trans (le_csSup bd mem) high]

open Filter Topology

/-- Four times the actual unrestricted finite channel supremum. -/
def value : ℝ := 4 * sSup cptpAttainable

theorem positive : 0 < value := by
  obtain ⟨s,hs⟩ := root_exists
  unfold value
  rw [cptpScores]
  linarith only [hs.lo,(unrestricted_interval hs).1]

theorem optimal : Eligible value := by
  apply (transfer positive).mpr
  unfold value
  exact le_of_eq (by ring)

/-- A normalized tuple of accepted vectors. Its dimension and its
two families of response unitaries are part of the data. -/
structure Sample where
  n : ℕ
  m : ℕ
  hn : 0 < n
  hm : 0 < m
  A : X → Mat (Player n)
  B : X → Mat (Player m)
  ha : ∀ x, reversible (A x)
  hb : ∀ x, reversible (B x)
  g : X → Space (World n m)
  fixed : ∀ i, questions A B i (g i) = g i
  unit : (∑ i, ‖g i‖^2) = 1

def Sample.energy (s : Sample) : ℝ := ‖∑ i, s.g i‖^2

theorem Sample.upper (s : Sample) : s.energy ≤ value := by
  simpa only [energy,s.unit,mul_one] using
    optimal s.n s.m s.hn s.hm s.A s.B s.ha s.hb s.g s.fixed

set_option maxHeartbeats 800000 in
theorem approach {q : ℝ} (hq : q < value) : ∃ s : Sample, q < s.energy := by
  let r := max q (value/2)
  have pr : 0 < r := lt_of_lt_of_le (half_pos positive) (le_max_right _ _)
  have rv : r < value := max_lt hq (half_lt_self positive)
  have fail : ¬ Eligible r := by
    intro hr
    have b := (transfer pr).mp hr
    unfold value at rv
    linarith only [b,rv]
  unfold Eligible TupleCap at fail
  push_neg at fail
  obtain ⟨n,m,hn,hm,A,B,ha,hb,g,fixed,gt⟩ := fail
  let z := ∑ i, ‖g i‖^2
  have gt' : r*z < ‖∑ i, g i‖^2 := gt
  have pz : 0 < z := by
    by_contra! bad
    have up : ‖∑ i, g i‖^2 ≤ value*z := optimal n m hn hm A B ha hb g fixed
    exact (not_lt_of_ge (mul_le_mul_of_nonpos_right rv.le bad)) (gt'.trans_le up)
  let t := (Real.sqrt z)⁻¹
  have one : t^2*z = 1 := by
    unfold t
    rw [inv_pow,Real.sq_sqrt pz.le,inv_mul_cancel₀ pz.ne']
  let f := fun i => t • g i
  have scale (v : Space (World n m)) : ‖t • v‖^2 = t^2 * ‖v‖^2 := by
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have fixed' : ∀ i, questions A B i (f i) = f i := by
    intro i
    unfold f
    rw [map_smul,fixed]
  have unit : (∑ i, ‖f i‖^2) = 1 := by
    simp only [f,scale,← Finset.mul_sum]
    exact one
  refine ⟨⟨n,m,hn,hm,A,B,ha,hb,f,fixed',unit⟩,?_⟩
  change q < ‖∑ i, t • g i‖^2
  rw [← Finset.smul_sum,scale]
  have pt : 0 < t := inv_pos.mpr (Real.sqrt_pos.2 pz)
  calc
    q ≤ r := le_max_left _ _
    _ = t^2 * (r*z) := by rw [mul_left_comm,one,mul_one]
    _ < _ := mul_lt_mul_of_pos_left gt' (pow_pos pt 2)

/-- No attainment assumption on the channel supremum is required. -/
theorem maximizing :
    ∃ s : ℕ → Sample, Tendsto (fun n => (s n).energy) atTop (𝓝 value) := by
  have approx (n : ℕ) : ∃ s : Sample, value - 1/((n : ℝ)+1) < s.energy :=
    approach (sub_lt_self _ (by positivity))
  choose s hs using approx
  refine ⟨s,?_⟩
  have low : Tendsto (fun n : ℕ => value - 1/((n : ℝ)+1)) atTop (𝓝 value) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := value)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds
    (fun n => (hs n).le) (fun n => (s n).upper)

theorem Sample.estimate (s : Sample) (i : X) (v : Space (World s.n s.m))
    (hv : ‖v‖ ≤ 1) :
    (⟪questions s.A s.B i (∑ j, s.g j),v⟫ - value*⟪s.g i,v⟫)^2 ≤
      value * (value-s.energy) := by
  have h := tests s.ha s.hb
  have cap := (caps h positive).mpr (optimal s.n s.m s.hn s.hm s.A s.B s.ha s.hb)
  exact probe h cap s.g s.fixed s.unit i v hv

theorem limitingTrial (s : ℕ → Sample)
    (high : Tendsto (fun n => (s n).energy) atTop (𝓝 value)) (i : X)
    (v : ∀ n : ℕ, Space (World (s n).n (s n).m)) (hv : ∀ n, ‖v n‖ ≤ 1)
    {a b : ℝ} (ha : Tendsto
      (fun n => ⟪questions (s n).A (s n).B i (∑ j, (s n).g j),v n⟫) atTop (𝓝 a))
    (hb : Tendsto (fun n => ⟪(s n).g i,v n⟫) atTop (𝓝 b)) :
    a = value*b :=
  SignedLimits.trial _ _ _ ha hb high fun n => (s n).estimate i (v n) (hv n)

end
end Cloning.SignedGame

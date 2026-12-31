import Operational
import Rail

/-!
End-to-end witness in the operational channel definitions. Two physical
uses include a spectator on the second depolarizing input. All real
identities are transported to actual complex Kraus actions by basis change.
-/
noncomputable section
open DepolarizingCriterion Matrix
open scoped Matrix ComplexOrder ENNReal

namespace QubitCapacity.Joint
open QubitCapacity.Rail

def bit : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i = 1)
  left_inv := by intro b; cases b <;> decide
  right_inv := by intro i; fin_cases i <;> decide

def K (k : Fin 2) : Mat 2 :=
  if k = 0 then !![1,0;0,(s : ℂ)] else !![0,(s : ℂ);0,0]

lemma ss : (s : ℂ) * s = 1 / 2 := by
  rw [← Complex.ofReal_mul, s_sq]
  norm_num

theorem tp : ∑ k : Fin 2, (K k)ᴴ * K k = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [K, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, ss]

/-- Half-amplitude damping in the finite Kraus model. -/
def A : QuantumChannel 2 2 := ⟨2, K, tp⟩

def V : Matrix (Fin (2*2)) (Fin 2) ℂ :=
  !![1,0;0,(s : ℂ);0,(s : ℂ);0,0]

lemma Viso : Vᴴ * V = 1 := by
  have four : ∀ f : Fin (2 * 2) → ℂ, (∑ i, f i) = f 0 + f 1 + f 2 + f 3 := by
    intro f
    exact Fin.sum_univ_four f
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [V, Matrix.mul_apply, Matrix.one_apply, four, ss]

def jointA : QuantumChannel 2 (2 * 2) where
  numKraus := 1
  kraus _ := V
  trace_preserving := by rw [Fin.sum_univ_one]; exact Viso

lemma kron_entries (X Y : Mat 2) (i j k l : Fin 2) :
    kronMat X Y (finProdFinEquiv (i,k)) (finProdFinEquiv (j,l)) =
        X i j * Y k l := by
  simp [kronMat, kronRect, Matrix.kroneckerMap_apply]

lemma iso_entry (i k a : Fin 2) :
    V (finProdFinEquiv (i,k)) a = K k i a := by
  fin_cases i <;> fin_cases k <;> fin_cases a <;> rfl

lemma iso_other (i k a : Fin 2) :
    V (finProdFinEquiv (i,k)) a = K i k a := by
  fin_cases i <;> fin_cases k <;> fin_cases a <;> rfl

theorem damping_ad : A.IsAntidegradable := by
  refine ⟨jointA, ?_, ?_⟩
  · intro X
    change (∑ _ : Fin 1, Vᴴ * kronMat X 1 * V) = ∑ k, (K k)ᴴ * X * K k
    rw [Fin.sum_univ_one]
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply]
    simp_rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [kron_entries, iso_entry, Matrix.one_apply, Fin.sum_univ_two]
    norm_num
    ring
  · intro Y
    change (∑ _ : Fin 1, Vᴴ * kronMat 1 Y * V) = ∑ k, (K k)ᴴ * Y * K k
    rw [Fin.sum_univ_one]
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply]
    simp_rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [kron_entries, iso_other, Matrix.one_apply, Fin.sum_univ_two]
    norm_num

theorem damping_zero : quantumCapacity A = 0 :=
  quantumCapacity_eq_zero_of_isAntidegradable A damping_ad

theorem damping_on_units (a b i j : Bool) :
    unitEntry A (bit a) (bit b) (bit i) (bit j) = (damp a b i j : ℂ) := by
  change (∑ k : Fin 2, K k (bit i) (bit a) * star (K k (bit j) (bit b))) = _
  rw [damp_kraus]
  cases a <;> cases b <;> cases i <;> cases j <;>
    norm_num [K, K₀, K₁, bit, Fin.sum_univ_two]

theorem depolarizing_on_units (q : ℝ) (h0 : 0 ≤ t q) (h1 : t q ≤ 1)
    (a b i j : Bool) :
    unitEntry (depolChannel (t q) h0 h1) (bit a) (bit b) (bit i) (bit j) =
      (dep q a b i j : ℂ) := by
  rw [unitEntry_eq_apply, depolChannel_apply]
  cases a <;> cases b <;> cases i <;> cases j <;>
    norm_num [depolApply, bit, dep, ketBra, Pi.single_apply, Matrix.one_apply,
      Matrix.trace, Matrix.diag, Fin.sum_univ_two, t, r] <;> ring

def wire : Bool × Bool ≃ Fin (2 * 2) :=
  (bit.prodCongr bit).trans finProdFinEquiv

def addUnit (n : ℕ) : Fin n ≃ Fin (1 * n) where
  toFun i := finProdFinEquiv (0, i)
  invFun i := (finProdFinEquiv.symm i).2
  left_inv := by intro i; simp
  right_inv := by
    intro i
    obtain ⟨⟨x,y⟩,rfl⟩ := finProdFinEquiv.surjective i
    have hx : x = 0 := Subsingleton.elim _ _
    simp [hx]

abbrev Four := Bits × Bool
def label : Four ≃ Fin ((2 * 2) ^ 2) :=
  order.trans (((wire.trans (addUnit _)).prodCongr wire).trans finProdFinEquiv)

def paired (q : ℝ) (h0 : 0 ≤ t q) (h1 : t q ≤ 1) :=
  (depolChannel (t q) h0 h1).tensor A

lemma paired_on_units (q : ℝ) (h0 : 0 ≤ t q) (h1 : t q ≤ 1)
    (a b i j : Bool × Bool) :
    unitEntry (paired q h0 h1) (wire a) (wire b) (wire i) (wire j) =
      (Rail.pair q a b i j : ℂ) := by
  unfold paired
  change unitEntry _ (finProdFinEquiv (bit a.1, bit a.2)) (finProdFinEquiv (bit b.1, bit b.2))
    (finProdFinEquiv (bit i.1, bit i.2)) (finProdFinEquiv (bit j.1, bit j.2)) = _
  rw [unitEntry_tensor, depolarizing_on_units, damping_on_units, ← Complex.ofReal_mul]
  rfl

theorem physical_entries (q : ℝ) (h0 : 0 ≤ t q) (h1 : t q ≤ 1)
    (a b i j : Four) :
    unitEntry ((paired q h0 h1).tensorPow 2) (label a) (label b) (label i) (label j) =
      (twoChannel q a b i j : ℂ) := by
  let C := paired q h0 h1
  let w : Four → Fin ((1 * (2*2)) * (2*2)) := fun x =>
    finProdFinEquiv (finProdFinEquiv ((0 : Fin 1), wire (order x).1), wire (order x).2)
  change unitEntry (((QuantumChannel.id 1).tensor C).tensor C) (w a) (w b) (w i) (w j) = _
  unfold w C
  rw [unitEntry_tensor, unitEntry_tensor, unitEntry_id_one, one_mul, paired_on_units,
    paired_on_units, ← Complex.ofReal_mul, twoChannel, two_pairs]

section Transport
variable {ι : Type} [Fintype ι] {d : ℕ} (e : ι ≃ Fin d)
def cv (x : ι → ℝ) : Fin d → ℂ := fun i => (x (e.symm i) : ℂ)
def cm (M : Matrix ι ι ℝ) : Mat d :=
  Matrix.of fun i j => (M (e.symm i) (e.symm j) : ℂ)

lemma cv_norm (x : ι → ℝ) : normSq (cv e x) = x ⬝ᵥ x := by
  unfold normSq dotProduct
  rw [← Equiv.sum_comp e]
  simp [cv, Complex.normSq_ofReal]

lemma cv_dot (x y : ι → ℝ) : innerC (cv e x) (cv e y) = ((x ⬝ᵥ y : ℝ) : ℂ) := by
  unfold innerC dotProduct
  rw [← Equiv.sum_comp e]
  simp [cv]

omit [Fintype ι] in
lemma cm_add (X Y : Matrix ι ι ℝ) : cm e (X+Y) = cm e X + cm e Y := by
  ext i j
  simp [cm]

lemma cm_mul (X Y : Matrix ι ι ℝ) : cm e (X*Y) = cm e X * cm e Y := by
  ext i j
  rw [Matrix.mul_apply, ← Equiv.sum_comp e]
  simp [cm, Matrix.mul_apply]

omit [Fintype ι] in
lemma cm_adj (X : Matrix ι ι ℝ) : (cm e X)ᴴ = cm e (Xᵀ) := by
  ext i j
  simp [cm]

lemma cm_trace (X : Matrix ι ι ℝ) : (cm e X).trace.re = X.trace := by
  unfold Matrix.trace
  rw [← Equiv.sum_comp e]
  simp [cm, Matrix.diag]

lemma cast_apply (K : Kernel ι ι) (C : QuantumChannel d d)
    (h : ∀ a b i j, unitEntry C (e a) (e b) (e i) (e j) = (K a b i j : ℂ))
    (x y : ι → ℝ) :
    C.apply (ketBra (cv e x) (cv e y)) = cm e (applyMap K (vecMulVec x y)) := by
  ext i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  rw [apply_eq_sum_unitEntry, ← Equiv.sum_comp e]
  simp_rw [← Equiv.sum_comp e (fun b => ketBra (cv e x) (cv e y) _ b * unitEntry C _ b _ _)]
  simp [cv, cm, ketBra, h, applyMap, vecMulVec_apply]
end Transport

def pole := cv label (pad u)
def tangent := cv label (pad v)

theorem physical_pair : IsOrthonormalPair pole tangent := by
  unfold IsOrthonormalPair IsUnitVec pole tangent
  rw [cv_norm, cv_norm, cv_dot, pad_dot, pad_dot, pad_dot]
  exact ⟨orthonormal.1, orthonormal.2.1, by rw [orthonormal.2.2]; simp⟩

theorem physical_ratio (q : ℝ) (h0 : 0 ≤ t q) (h1 : t q ≤ 1) :
    sldRatio ((paired q h0 h1).tensorPow 2) pole tangent = ratio q := by
  let T := (paired q h0 h1).tensorPow 2
  have acted (x y : Four → ℝ) :
      T.apply (ketBra (cv label x) (cv label y)) =
        cm label (applyMap (twoChannel q) (vecMulVec x y)) :=
    cast_apply label _ T (physical_entries q h0 h1) x y
  have syl : T.apply (ketBra pole pole) * cm label (twoWitness q) +
      cm label (twoWitness q) * T.apply (ketBra pole pole) = T.apply (ketBra tangent pole) := by
    unfold pole tangent
    rw [acted, acted, ← cm_mul, ← cm_mul, ← cm_add, two_sylvester q (by unfold t at h0; linarith)]
  rw [ratio_of_sylvester T pole tangent (cm label (twoWitness q)) syl]
  unfold tangent pole
  rw [acted, cm_adj, ← cm_mul, cm_trace, ← Matrix.trace_transpose,
    Matrix.transpose_mul, Matrix.transpose_transpose, two_ratio]

theorem excess_at_target :
    2 * sldRatio ((paired q₀ (by norm_num [t,q₀]) (by norm_num [t,q₀])).tensorPow 2)
      pole tangent - 1 = 36723383 / 11307150000000 := by
  rw [physical_ratio, excess_exact]

theorem joint_codes (q : ℝ) (h0 : 0 ≤ q) (hq : q ≤ q₀) :
    Codes ((depolChannel (1-4*q/3)
      (by unfold q₀ at hq; linarith) (by linarith)).tensor A) := by
  apply (codes_iff_ratio _).mpr
  refine ⟨2, by decide, pole, tangent, physical_pair, ?_⟩
  exact (physical_ratio q (by unfold t; unfold q₀ at hq; linarith)
    (by unfold t; linarith)) ▸ strict_of_le h0 hq

theorem joint_positive :
    0 < quantumCapacity ((depolChannel (1-4*(4873/20000)/3)
      (by norm_num) (by norm_num)).tensor A) :=
  (codes_iff_positive _).mp (joint_codes q₀ (by norm_num [q₀]) le_rfl)

end QubitCapacity.Joint
#print axioms QubitCapacity.Joint.damping_ad
#print axioms QubitCapacity.Joint.damping_zero
#print axioms QubitCapacity.Joint.physical_entries
#print axioms QubitCapacity.Joint.physical_pair
#print axioms QubitCapacity.Joint.physical_ratio
#print axioms QubitCapacity.Joint.excess_at_target
#print axioms QubitCapacity.Joint.joint_codes
#print axioms QubitCapacity.Joint.joint_positive

import Battery.WitnessPauli

/-!
# The terms and a joint eigenvector

For every vertex `i`, the string `P i` on the pair register uses `X` on
outgoing edges and `Z` on incoming edges. The battery term is `Z i` times
this string on the battery. The charger term is `X i` times its copy on
the auxiliary register.
-/

noncomputable section

namespace Battery.Witness

open Finset Matrix

variable {ι : Type} [LinearOrder ι] [Fintype ι]

/-- Incoming-edge contribution to the diagonal sign. -/
def edgeZ (i : ι) (x : Aux ι) (j : ι) : ℂ :=
  if h : j < i then zBit (x ⟨(j, i), h⟩) else 1

def zEdges (i : ι) (x : Aux ι) : ℂ := ∏ j, edgeZ i x j

@[simp] theorem zEdges_star (i : ι) (x : Aux ι) :
    star (zEdges i x) = zEdges i x := by
  unfold zEdges
  rw [star_prod]
  apply prod_congr rfl
  intro j _
  by_cases h : j < i <;> simp [edgeZ, h]

@[simp] theorem zEdges_sq (i : ι) (x : Aux ι) :
    zEdges i x * zEdges i x = 1 := by
  unfold zEdges
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro j _
  by_cases h : j < i <;> simp [edgeZ, h]

/-- Two different strings share a single edge. Its sign changes exactly
when the first string applies `X` at that edge and the second applies `Z`. -/
theorem zEdges_toggle (i j : ι) (x : Aux ι) :
    zEdges i (toggle j x) = if j < i then -zEdges i x else zEdges i x := by
  have hrest : (∏ k ∈ univ.erase j, edgeZ i (toggle j x) k) =
      ∏ k ∈ univ.erase j, edgeZ i x k := by
    apply prod_congr rfl
    intro k hk
    have hkj : k ≠ j := (mem_erase.mp hk).1
    by_cases h : k < i <;> simp [edgeZ, toggle, h, hkj]
  unfold zEdges
  rw [← mul_prod_erase _ (edgeZ i (toggle j x)) (mem_univ j),
    ← mul_prod_erase _ (edgeZ i x) (mem_univ j), hrest]
  by_cases h : j < i <;> simp [edgeZ, toggle, h]

def bWeight (i : ι) (x : Basis ι) : ℂ :=
  zBit (x.1 (.inl i)) * zEdges i (edges x.1)

def cWeight (i : ι) (x : Basis ι) : ℂ := zEdges i x.2

theorem bWeight_bFlip (i : ι) (x : Basis ι) : bWeight i (bFlip i x) = bWeight i x := by
  simp [bWeight, zEdges_toggle]

theorem cWeight_cFlip (i : ι) (x : Basis ι) : cWeight i (cFlip i x) = cWeight i x := by
  simp [cWeight, zEdges_toggle]

theorem bWeight_cFlip (i j : ι) (x : Basis ι) :
    bWeight i (cFlip j x) = if i = j then -bWeight i x else bWeight i x := by
  unfold bWeight
  rw [cFlip_edges]
  by_cases h : i = j <;> simp [cFlip, h]

theorem cWeight_bFlip (i j : ι) (x : Basis ι) :
    cWeight i (bFlip j x) = cWeight i x := rfl

def B (i : ι) : Op ι := signed (bFlip i) (bWeight i)

def C (i : ι) : Op ι := signed (cFlip i) (cWeight i)

theorem B_star (i : ι) : star (B i) = B i := by
  apply signed_star _ _ (bFlip_inv i) (bWeight_bFlip i)
  intro x
  simp [bWeight, mul_comm]

theorem C_star (i : ι) : star (C i) = C i := by
  apply signed_star _ _ (cFlip_inv i) (cWeight_cFlip i)
  intro x
  simp [cWeight]

theorem B_square (i : ι) : B i * B i = 1 := by
  apply signed_square _ _ (bFlip_inv i) (bWeight_bFlip i)
  intro x
  unfold bWeight
  rw [mul_mul_mul_comm, zBit_sq, zEdges_sq, one_mul]

theorem C_square (i : ι) : C i * C i = 1 := by
  apply signed_square _ _ (cFlip_inv i) (cWeight_cFlip i)
  intro x
  exact zEdges_sq i x.2

theorem C_anticomm_lt (i j : ι) (h : i < j) :
    C i * C j = -(C j * C i) := by
  apply Matrix.ext
  intro x y
  unfold C
  rw [Matrix.neg_apply, signed_mul, signed_mul, signed_apply, signed_apply, cFlip_comm i j]
  by_cases e : y = cFlip j (cFlip i x) <;>
    simp [e, cWeight, zEdges_toggle, h, not_lt.mpr h.le, mul_comm]

theorem C_anticomm (i j : ι) (h : i ≠ j) :
    C i * C j = -(C j * C i) := by
  rcases lt_or_gt_of_ne h with hij | hji
  · exact C_anticomm_lt i j hij
  · rw [C_anticomm_lt j i hji, neg_neg]

theorem CB_same (i : ι) : C i * B i = -(B i * C i) := by
  apply Matrix.ext
  intro x y
  unfold B C
  rw [Matrix.neg_apply, signed_mul, signed_mul, signed_apply, signed_apply, bcFlip_comm]
  by_cases e : y = cFlip i (bFlip i x) <;>
    simp [e, cWeight_bFlip, bWeight_cFlip, mul_comm]

theorem BC_distinct (i j : ι) (h : i ≠ j) : B i * C j = C j * B i := by
  apply Matrix.ext
  intro x y
  unfold B C
  rw [signed_mul, signed_mul, signed_apply, signed_apply, bcFlip_comm]
  by_cases e : y = cFlip j (bFlip i x) <;>
    simp [e, cWeight_bFlip, bWeight_cFlip, h, mul_comm]

/-- The dedicated part of the joint eigenvector. -/
def phase (x : Bits ι) : ℂ := ∏ j, phaseBit (x (.inl j))

theorem phase_step (i : ι) (x : Basis ι) :
    zBit (x.1 (.inl i)) * phase (cFlip i (bFlip i x)).1 = Complex.I * phase x.1 := by
  have hrest :
      (∏ j ∈ univ.erase i, phaseBit ((cFlip i (bFlip i x)).1 (.inl j))) =
        ∏ j ∈ univ.erase i, phaseBit (x.1 (.inl j)) := by
    apply prod_congr rfl
    intro j hj
    have hji : j ≠ i := (mem_erase.mp hj).1
    simp [cFlip, hji]
  unfold phase
  rw [← mul_prod_erase _ (fun j => phaseBit ((cFlip i (bFlip i x)).1 (.inl j))) (mem_univ i),
    ← mul_prod_erase _ (fun j => phaseBit (x.1 (.inl j))) (mem_univ i), hrest,
    ← mul_assoc, ← mul_assoc]
  simp [cFlip, phaseBit_flip]

/-- Each column is the same unnormalised state. Its pair registers are a
vectorised identity and its dedicated qubits each have amplitudes `(1, I)`. -/
def W (ι : Type) [LinearOrder ι] [Fintype ι] : Op ι :=
  Matrix.of fun x _ => if edges x.1 = x.2 then phase x.1 else 0

theorem W_ne_zero : W ι ≠ 0 := by
  let x : Basis ι := (fun _ => false, fun _ => false)
  intro h
  have he : W ι x x = (0 : ℂ) := congrArg (fun A : Op ι => A x x) h
  have hx : edges x.1 = x.2 := rfl
  rw [W, Matrix.of_apply, if_pos hx] at he
  simp [x, phase, phaseBit] at he

theorem BC_eigen (i : ι) : (B i * C i) * W ι = Complex.I • W ι := by
  apply Matrix.ext
  intro x y
  unfold B C
  rw [mul_assoc, signed_mul, signed_mul, Matrix.smul_apply, smul_eq_mul, cWeight_bFlip]
  simp only [W, Matrix.of_apply, cFlip_edges, bFlip_edges, cFlip_aux, bFlip_aux, toggle_eq_iff]
  by_cases e : edges x.1 = x.2
  · rw [if_pos e, if_pos e]
    unfold bWeight cWeight
    rw [e, mul_assoc, ← mul_assoc (zEdges i x.2), zEdges_sq, one_mul]
    exact phase_step i x
  · simp [e]

end Battery.Witness

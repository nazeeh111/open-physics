import Q733.Code
import Q733.Bound

/-! Saturation of the physical spin-reversal identity by a second vector.
The ordered channel has twice the coefficients of 3 id + E₂. -/
namespace Q733.Binary
noncomputable section
open Matrix Finset
open scoped Matrix
set_option maxHeartbeats 380000
set_option maxRecDepth 4096
attribute [local irreducible] doubles symbols

theorem channel_pairs (A : Op) : channel A = (6:ℂ) • A + (2:ℂ) • pairs A := by
  let T : Op →ₗ[ℂ] Op := (6:ℂ) • LinearMap.id + (2:ℂ) • pairs
  have e (p : Label) : channel (W p) = T (W p) := by
    simp only [T, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      channel_W, pairs_W, add_smul]
  change channel A = T A
  apply smul_right_injective _ (by norm_num : (128:ℂ) ≠ 0)
  change (128:ℂ) • channel A = (128:ℂ) • T A
  rw [← map_smul, ← map_smul, ← inverse A, map_sum, map_sum]
  exact sum_congr rfl fun p _ => by rw [map_smul, map_smul, e]

def doubleEnergy (w x : Col) : ℝ :=
  ∑ p ∈ doubles, Complex.normSq ((wᴴ * W p * x) () ())

lemma outer_entry (w x : Col) : (wᴴ * outer x * w) () () =
    (Complex.normSq ((wᴴ * x) () ()) : ℂ) := by
  have e : wᴴ * outer x * w = (wᴴ * x) * (wᴴ * x)ᴴ := by
    simp only [outer, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [e, Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj]

lemma pair_energy (w x : Col) :
    ((wᴴ * pairs (outer x) * w) () ()).re = doubleEnergy w x := by
  simp only [pairs,LinearMap.sum_apply,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.sum_apply,re_sum,doubleEnergy]
  refine sum_congr rfl fun p _ => ?_
  have s : sand p (outer x) = outer (W p * x) := by
    change W p * outer x * (W p)ᴴ = _
    simp only [outer, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [s,outer_entry,← Matrix.mul_assoc,Complex.ofReal_re]

lemma channel_energy (w x : Col) :
    ((wᴴ * channel (outer x) * w) () ()).re =
      6*Complex.normSq ((wᴴ * x) () ()) + 2*doubleEnergy w x := by
  rw [channel_pairs,Matrix.mul_add,Matrix.add_mul, Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.smul_mul, Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,
    outer_entry,← pair_energy]
  simp [smul_eq_mul,Complex.mul_re]

theorem spin_energy (w x : Col) (hw : wᴴ * w = 1)
    (ht : coeff (outer x) 0 = 1) (pure : ∀ p, wt p=2 → coeff (outer x) p=0) :
    3*Complex.normSq ((wᴴ * x) () ()) + doubleEnergy w x +
    3*Complex.normSq ((wᴴ * flip x) () ()) + doubleEnergy w (flip x) = 3 := by
  have e : ((wᴴ * transfer (outer x) * w) () ()).re = 6 := by
    rw [flat _ pure ht, Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hw]
    simp
  rw [transfer_apply,flip_outer,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,
    Complex.add_re,channel_energy,channel_energy] at e
  linarith only [e]

lemma spin_exchange_zero (w x : Col) (p : Label) (h : wᴴ * W p * flip x = 0) :
    xᴴ * W p * flip w = 0 := by
  let c := char (p+omega).2 (p+omega).1
  have ht : (W p * W omega)ᵀ = c • (W p * W omega) := by
    rw [product, Matrix.transpose_smul,trans,smul_comm]
  have ht' : W p * W omega = c • (W p * W omega)ᵀ := by
    rw [ht,smul_smul,char_sq,one_smul]
  have h' : wᴴ * (W p * W omega) * (xᴴ)ᵀ = 0 := by
    simpa only [flip, Matrix.mul_assoc] using h
  have q := congrArg Matrix.transpose h'
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero,
    Matrix.mul_assoc] at q
  rw [flip,← Matrix.mul_assoc (xᴴ * W p),Matrix.mul_assoc xᴴ,ht',
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,Matrix.transpose_mul,
    Matrix.mul_assoc,q,smul_zero]

/-- The input energy is calculated from spin pairings in the paper.
Every individual weight-two transition to the flipped vector then vanishes. -/
theorem spin_saturation (w x : Col) (hw : wᴴ * w = 1)
    (ht : coeff (outer x) 0 = 1) (pure : ∀ p, wt p=2 → coeff (outer x) p=0)
    (sat : doubleEnergy w x = 3) :
    ∀ p ∈ doubles, xᴴ * W p * flip w = 0 := by
  have e := spin_energy w x hw ht pure
  have bound : doubleEnergy w (flip x) ≤ 0 := by
    linarith only [e,sat,Complex.normSq_nonneg ((wᴴ*x) () ()),
      Complex.normSq_nonneg ((wᴴ*flip x) () ())]
  intro p hp
  have v := single_le_sum (s:=doubles)
    (f:=fun q => Complex.normSq ((wᴴ * W q * flip x) () ()))
    (fun _ _ => Complex.normSq_nonneg _) hp
  have h := le_antisymm (v.trans bound) (Complex.normSq_nonneg _)
  apply spin_exchange_zero
  ext i j
  cases i
  cases j
  exact Complex.normSq_eq_zero.mp h

/-- The energy input can itself be obtained from detection between two
other codewords and a termwise transfer of squared absolute values.
Column x corresponds to one of the two spin partners, y to the other,
z to the remaining codeword and w to the auxiliary cubic. -/
theorem saturation_from_pairings (w x y z : Col)
    (hw : wᴴ * w = 1) (hz : zᴴ * z = 1)
    (tx : coeff (outer x) 0 = 1) (ty : coeff (outer y) 0 = 1)
    (px : ∀ p, wt p=2 → coeff (outer x) p=0)
    (py : ∀ p, wt p=2 → coeff (outer y) p=0)
    (hy : zᴴ * y = 0) (hs : zᴴ * flip y = 0)
    (det : ∀ p, wt p=2 → zᴴ * W p * y = 0)
    (h : ∀ p ∈ doubles, Complex.normSq ((wᴴ * W p * x) () ()) =
      Complex.normSq ((zᴴ * W p * flip y) () ())) :
    ∀ p ∈ doubles, xᴴ * W p * flip w = 0 := by
  have e : doubleEnergy z y = 0 := by
    unfold doubleEnergy
    refine sum_eq_zero fun p hp => ?_
    rw [det p (doubles_wt hp),Matrix.zero_apply,map_zero]
  have r := spin_energy z y hz ty py
  rw [hy,hs,Matrix.zero_apply,map_zero,e] at r
  have step : doubleEnergy w x = doubleEnergy z (flip y) := sum_congr rfl h
  exact spin_saturation w x hw tx px (by linarith only [r,step])


end
end Q733.Binary

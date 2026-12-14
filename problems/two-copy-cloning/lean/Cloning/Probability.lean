import Cloning.Attainment
import Mathlib.Data.Matrix.Kronecker

/-! # The set of cloning probabilities

Every finite strategy gives a number between zero and one. In
particular its supremum is defined in the reals, so the achievable
score theorem gives a lower bound on that supremum. -/

namespace Cloning.Game

open scoped ComplexOrder Kronecker
open Matrix
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

def projection (P : Mat I) : Prop := P.conjTranspose = P ∧ P * P = P

omit [Fintype I] [Fintype J] in
lemma adj_tensor (A : Mat I) (B : Mat J) :
    (A ⊗ₖ B).conjTranspose = A.conjTranspose ⊗ₖ B.conjTranspose := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [mul_comm]

theorem tensor_projection {A : Mat I} {B : Mat J} (ha : projection A)
    (hb : projection B) : projection (A ⊗ₖ B) := by
  unfold projection
  rw [adj_tensor, ha.1, hb.1, ← mul_kronecker_mul, ha.2, hb.2]
  exact ⟨rfl, rfl⟩

theorem projection_one [DecidableEq I] : projection (1 : Mat I) := by simp [projection]

theorem move_projection {A : Mat I} (h : projection A) (e : J ≃ I) :
    projection (A.submatrix e e) := by
  unfold projection
  rw [conjTranspose_submatrix, h.1, submatrix_mul_equiv, h.2]
  exact ⟨rfl,rfl⟩

def bell : Mat X := fun i j => phi i.1 i.2 * star (phi j.1 j.2)

theorem bell_projection : projection bell := by
  have h : ∑ i : X, star (phi i.1 i.2) * phi i.1 i.2 = (1:ℂ) := by
    have hr : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1/2 := by
      rw [← sq, div_pow, Real.sq_sqrt (by norm_num), one_pow]
    have hv : star (↑(1 / Real.sqrt 2 : ℝ) : ℂ) * (↑(1 / Real.sqrt 2 : ℝ) : ℂ) = 1/2 := by
      simpa using congrArg Complex.ofReal hr
    rw [Circuit.four]
    simp only [phi, if_pos rfl, if_neg (by decide : (0:Q) ≠ 1),
      if_neg (by decide : (1:Q) ≠ 0), hv, star_zero, zero_mul]
    norm_num at hv ⊢
    rw [hv]
    norm_num
  constructor
  · ext i j
    simp [bell,mul_comm]
  · ext i j
    simp only [Matrix.mul_apply, bell]
    calc
      _ = phi i.1 i.2 * (∑ k : X, star (phi k.1 k.2) * phi k.1 k.2) * star (phi j.1 j.2) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by rw [h,mul_one]

abbrev Site := X × Q

def side (x r a b : Q) : Site := if x = 0 then ((r,a),b) else ((r,b),a)
def reverseSide (x : Q) (p : Site) : Q × Q :=
  if x = 0 then (p.1.2,p.2) else (p.2,p.1.2)

def layout {n m : ℕ} (x : X) : World n m ≃ Site × Site × Fin n × Fin m where
  toFun
    | ((r,s),(a,b,e),(c,d,f)) => (side x.1 r a c, side x.2 s b d, e, f)
  invFun
    | (v,w,e,f) =>
      ((v.1.1, w.1.1), ((reverseSide x.1 v).1, (reverseSide x.2 w).1,e),
        ((reverseSide x.1 v).2, (reverseSide x.2 w).2,f))
  left_inv := by
    rintro ⟨⟨r,s⟩,⟨a,b,e⟩,⟨c,d,f⟩⟩
    by_cases h : x.1 = 0 <;> by_cases k : x.2 = 0 <;> simp [side, reverseSide, h, k]
  right_inv := by
    rintro ⟨⟨⟨r,a⟩,b⟩,⟨⟨s,c⟩,d⟩,e,f⟩
    by_cases h : x.1 = 0 <;> by_cases k : x.2 = 0 <;> simp [side, reverseSide, h, k]

def half : Mat Site := bell ⊗ₖ (1 : Mat Q)

lemma half_entry (x r a b s c d : Q) :
    half (side x r a b) (side x s c d) = test x r a b s c d := by
  by_cases h : x = 0 <;> simp [half, bell, side, test, h, Matrix.one_apply]

theorem check_projection {n m : ℕ} (x : X) : projection (check (n := n) (m := m) x) := by
  have hh : projection half := tensor_projection bell_projection projection_one
  let H : Mat (Site × Site × Fin n × Fin m) :=
    half ⊗ₖ (half ⊗ₖ ((1 : Mat (Fin n)) ⊗ₖ (1 : Mat (Fin m))))
  have eq : check x = H.submatrix (layout (n := n) (m := m) x) (layout x) := by
    ext ⟨⟨r,s⟩,⟨a,b,e⟩,⟨c,d,f⟩⟩ ⟨⟨t,u⟩,⟨g,h,l⟩,⟨v,w,k⟩⟩
    simp only [Matrix.submatrix_apply, H, layout, Equiv.coe_fn_mk, Matrix.kronecker_apply,
      half_entry, Matrix.one_apply, check, mul_assoc]
  rw [eq]
  exact move_projection (tensor_projection hh (tensor_projection hh
    (tensor_projection projection_one projection_one))) (layout x)

theorem tensor_isometry [DecidableEq I] [DecidableEq J] {U : Mat I} {V : Mat J}
    (hu : U.conjTranspose * U = 1) (hv : V.conjTranspose * V = 1) :
    (U ⊗ₖ V).conjTranspose * (U ⊗ₖ V) = 1 := by
  rw [adj_tensor, ← mul_kronecker_mul, hu, hv, one_kronecker_one]

theorem joint_isometry {n m : ℕ} {A : Mat (Player n)} {B : Mat (Player m)}
    (ha : reversible A) (hb : reversible B) :
    (both A B).conjTranspose * both A B = 1 := by
  have eq : both A B = (1 : Mat X) ⊗ₖ (A ⊗ₖ B) := by
    ext ⟨r,a,b⟩ ⟨s,c,d⟩
    simp [both, Matrix.one_apply, mul_assoc]
  rw [eq]
  exact tensor_isometry (by simp) (tensor_isometry ha.2 hb.2)

lemma trace_nonnegative {d : Mat I} (hd : density d) (L : Mat I) :
    0 ≤ (L * d * L.conjTranspose).trace.re := by
  apply (Complex.nonneg_iff.mp ?_).1
  unfold Matrix.trace
  apply Finset.sum_nonneg
  intro i _
  let z : I → ℂ := fun j => L.conjTranspose j i
  have h := hd.1.2 z
  rw [Matrix.mul_assoc]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  simpa [z, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply] using h

lemma single_probability [DecidableEq I] {d P W : Mat I}
    (hd : density d) (hp : projection P) (hw : W.conjTranspose * W = 1) :
    (P * W * d * W.conjTranspose).trace.re ∈ Set.Icc (0:ℝ) 1 := by
  have lower (A : Mat I) (ha : projection A) :
      0 ≤ (A * W * d * W.conjTranspose).trace.re := by
    have t := trace_nonnegative hd (A * W)
    rw [Matrix.conjTranspose_mul, ha.1, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ A,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ha.2] at t
    exact t
  refine ⟨lower P hp, ?_⟩
  have hc : projection (1 - P) := by
    constructor
    · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hp.1]
    · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hp.2, sub_self, sub_zero]
  have c := lower (1 - P) hc
  have tr : (W * d * W.conjTranspose).trace = 1 := by
    rw [Matrix.trace_mul_cycle, hw, Matrix.one_mul, hd.2]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub, tr,
    Complex.sub_re, Complex.one_re] at c
  exact sub_nonneg.mp c

theorem score_bounds {p : ℝ} (hp : p ∈ attainable) : p ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨n,m,_,_,d,A,B,hd,ha,hb,rfl⟩ := hp
  have prob (x : X) := single_probability hd (check_projection x) (joint_isometry (ha x) (hb x))
  unfold score
  constructor
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => (prob x).1)
  · have b := Finset.sum_le_sum (s := Finset.univ) fun x _ => (prob x).2
    have c : (∑ _x : X, (1:ℝ)) = 4 := by rw [Circuit.four]; norm_num
    rw [c] at b
    linarith

theorem lower_bound {s : ℝ} (h : Root s) : (s + 4) / 16 ≤ sSup attainable :=
  le_csSup ⟨1, fun _ hp => (score_bounds hp).2⟩ (Circuit.achievable h)

end
end Cloning.Game

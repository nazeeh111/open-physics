import CQC.CoverBasis

/-! Simultaneous rotations of a qubit pair. If just one readout is fair,
arbitrarily small rotations make both means nonzero without changing
the state or the transition matrices of either party. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Cover.Boundary
open scoped Matrix ComplexOrder

theorem anti_diagonal {C : Mat A} (h : ∀ i, C i i = 0) : signs * C = -(C * signs) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [signs, diagonal_mul, mul_diagonal, h]

theorem axes_anti {U V : Frame A} (h : unbiased U V) :
    axis U * axis V = -(axis V * axis U) := by
  have e := anti_diagonal (zero_diagonal h)
  have t := congrArg (fun Y : Mat A => (U : Mat A) * Y * star (U : Mat A)) e
  dsimp only at t
  have id (C : Mat A) : (U : Mat A) * (star (U : Mat A) * C) = C := by
    rw [← Matrix.mul_assoc, onto, one_mul]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, onto, Matrix.mul_one, id] at t
  change (U : Mat A) * signs * star (U : Mat A) * axis V =
    -(axis V * ((U : Mat A) * signs * star (U : Mat A)))
  simpa only [Matrix.mul_assoc] using t

def rotC (t : ℝ) := (1-t^2)/(1+t^2)
def rotS (t : ℝ) := 2*t/(1+t^2)

theorem circle (t : ℝ) : rotC t ^ 2 + rotS t ^ 2 = 1 := by
  unfold rotC rotS
  have h : 0 < 1+t^2 := by positivity
  field_simp
  ring

theorem positive_arc {t : ℝ} (ht : 0 < t) (hh : t < 1/4) :
    0 < rotS t ∧ rotS t < rotC t := by
  unfold rotS rotC
  refine ⟨by positivity, (div_lt_div_iff_of_pos_right (by positivity)).mpr ?_⟩
  nlinarith

def turn (X Z : Mat A) (t : ℝ) : Mat A :=
  rotC t • (1 : Mat A) + rotS t • (Z * X)

theorem turn_star (U V : Frame A) (t : ℝ) :
    star (turn (axis U) (axis V) t) = turn (axis V) (axis U) t := by
  rw [turn, turn, star_add, star_smul, star_smul, Matrix.star_mul,
      star_trivial (rotC t), star_trivial (rotS t), star_one]
  have a : star (axis U) = axis U := (axis_hermitian U).eq
  have b : star (axis V) = axis V := (axis_hermitian V).eq
  rw [a,b]

theorem turn_inv {X Z : Mat A} (hx : X*X = 1) (hz : Z*Z = 1)
    (he : X*Z = -(Z*X)) (t : ℝ) : turn X Z t * turn Z X t = 1 := by
  have h : Z * X * (X * Z) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc X, hx, Matrix.one_mul, hz]
  simp only [turn, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, h,
    Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul]
  rw [he, smul_neg]
  rw [mul_comm (rotS t) (rotC t), ← sq, ← sq]
  have g := congrArg (fun a : ℝ => a • (1 : Mat A)) (circle t)
  simp only [add_smul, one_smul] at g
  refine Eq.trans ?_ g
  abel

def motion {Q R : Setting} (h : paired Q R) (t : ℝ) : Frame A :=
  ⟨turn (axis Q.first) (axis R.first) t, by
    refine ⟨?_,?_⟩
    · rw [turn_star]
      exact turn_inv (axis_square _) (axis_square _) (by rw [axes_anti h.1, neg_neg]) t
    · rw [turn_star]
      exact turn_inv (axis_square _) (axis_square _) (axes_anti h.1) t⟩

def move (S : Setting) (V : Frame A) : Setting := ⟨V*S.first,S.second⟩

theorem move_pair {Q R : Setting} (h : paired Q R) (V : Frame A) :
    paired (move Q V) (move R V) := by
  refine ⟨fun i j => ?_,h.2⟩
  change Complex.normSq ((star ((V : Mat A) * (Q.first : Mat A)) *
    ((V : Mat A) * (R.first : Mat A))) i j) = _
  rw [Matrix.star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (star (V : Mat A)),
    isometry, Matrix.one_mul]
  exact h.1 i j

theorem turn_axis {X Z : Mat A} (hx : X*X = 1) (hz : Z*Z = 1)
    (he : X*Z = -(Z*X)) (t : ℝ) :
    turn X Z t * X * turn Z X t =
    (rotC t ^ 2 - rotS t ^ 2) • X + (2 * rotC t * rotS t) • Z := by
  have a : Z * X * X = Z := by rw [Matrix.mul_assoc, hx, Matrix.mul_one]
  have b : X * (X * Z) = Z := by rw [← Matrix.mul_assoc, hx, Matrix.one_mul]
  have d : Z * (X * Z) = -X := by
    rw [he, Matrix.mul_neg, ← Matrix.mul_assoc, hz, Matrix.one_mul]
  simp only [turn, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    a, b, d, Matrix.one_mul, Matrix.mul_one, smul_add, smul_neg, smul_smul]
  rw [mul_comm (rotS t) (rotC t), ← sq, ← sq,
     show 2 * rotC t * rotS t = rotC t * rotS t + rotC t * rotS t by ring,
     sub_smul, add_smul]
  abel

theorem axis_move (S : Setting) (V : Frame A) :
    axis (move S V).first = (V : Mat A) * axis S.first * star (V : Mat A) := by
  change (V : Mat A) * (S.first : Mat A) * signs * star ((V : Mat A) * S.first) = _
  simp only [axis, Matrix.star_mul, Matrix.mul_assoc]

theorem first_move {Q R : Setting} (h : paired Q R) (t : ℝ) :
    axis (move Q (motion h t)).first = (rotC t ^ 2 - rotS t ^ 2) • axis Q.first +
      (2 * rotC t * rotS t) • axis R.first := by
  rw [axis_move]
  dsimp only [motion]
  rw [turn_star]
  exact turn_axis (axis_square _) (axis_square _) (axes_anti h.1) t

theorem second_move {Q R : Setting} (h : paired Q R) (t : ℝ) :
    axis (move R (motion h t)).first = (rotC t ^ 2 - rotS t ^ 2) • axis R.first -
      (2 * rotC t * rotS t) • axis Q.first := by
  rw [axis_move]
  dsimp only [motion]
  rw [turn_star]
  have e := axes_anti h.1
  have a : axis R.first * axis Q.first * axis R.first = -axis Q.first := by
    rw [Matrix.mul_assoc, e, Matrix.mul_neg, ← Matrix.mul_assoc, axis_square, Matrix.one_mul]
  have b : axis R.first * (axis Q.first * axis R.first) = -axis Q.first := by
    rw [← Matrix.mul_assoc, a]
  have d : -axis Q.first * (axis Q.first * axis R.first) = -axis R.first := by
    rw [Matrix.neg_mul, ← Matrix.mul_assoc, axis_square, Matrix.one_mul]
  simp only [turn, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, a, b, d,
    Matrix.one_mul, Matrix.mul_one, smul_smul]
  simp only [smul_add, smul_neg, smul_smul]
  rw [mul_comm (rotS t) (rotC t), ← sq, ← sq,
     show 2 * rotC t * rotS t = rotC t * rotS t + rotC t * rotS t by ring,
     sub_smul, add_smul]
  abel

theorem mean_turn {Q R : Setting} (h : paired Q R) (t : ℝ) (M : Mat AB) :
    mean (bornTable (move Q (motion h t)) M) =
      (rotC t ^ 2 - rotS t ^ 2) * mean (bornTable Q M) +
        2 * rotC t * rotS t * mean (bornTable R M) ∧
    mean (bornTable (move R (motion h t)) M) =
      (rotC t ^ 2 - rotS t ^ 2) * mean (bornTable R M) -
        2 * rotC t * rotS t * mean (bornTable Q M) := by
  simp only [born_mean, bias, first_move, second_move, Matrix.mul_add, Matrix.mul_sub,
    Matrix.mul_smul, trace_smul, trace_add, trace_sub, Complex.add_re, Complex.sub_re,
    Complex.smul_re, smul_eq_mul, and_self]

theorem arc_nonzero {Q R : Setting} (h : paired Q R) {t : ℝ}
    (ht : 0 < t) (hh : t < 1/4) (M : Mat AB)
    (he : (mean (bornTable Q M) = 0 ∧ mean (bornTable R M) ≠ 0) ∨
          (mean (bornTable R M) = 0 ∧ mean (bornTable Q M) ≠ 0)) :
    0 < smallMean (move Q (motion h t)) (move R (motion h t)) M := by
  obtain ⟨a, b⟩ := positive_arc ht hh
  have g : 0 < 2 * rotC t * rotS t := by have := a.trans b; positivity
  have k : 0 < rotC t ^ 2 - rotS t ^ 2 := by nlinarith
  obtain ⟨e,f⟩ := mean_turn h t M
  rw [smallMean, e, f, lt_min_iff, abs_pos, abs_pos]
  rcases he with ⟨u,v⟩|⟨u,v⟩ <;> simp [u, v, k.ne', g.ne']

end CQC.Cover.Physical

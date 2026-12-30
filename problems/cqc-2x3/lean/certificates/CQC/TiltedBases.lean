import CQC.TiltedRecord

/-! Close the example with explicit unitary bases. In coordinates given by
the two qubit signal vectors, Q is the transpose of the real rotation.
R multiplies that matrix by the Hadamard matrix. The qutrit uses Fourier
columns (the two nonreal entries in a column are conjugates). -/
noncomputable section
namespace CQC.Cover.Support.Tilt
open CQC.Entropy CQC.Cover.Physical CQC.Cover.Boundary Matrix
open scoped Matrix ComplexOrder
set_option maxHeartbeats 8000000

def turn (s : ℝ) : Mat Physical.A :=
  !![Complex.mk (20*s) 0, Complex.mk s 0;
     Complex.mk (-s) 0, Complex.mk (20*s) 0]

def had (s : ℝ) : Mat Physical.A :=
  !![Complex.mk s 0, Complex.mk s 0;
     Complex.mk s 0, Complex.mk (-s) 0]

def fourier (s : ℝ) : Mat Physical.B :=
  !![Complex.mk s 0, Complex.mk s 0, Complex.mk s 0;
     Complex.mk s 0, Complex.mk (-s/2) (1/2), Complex.mk (-s/2) (-1/2);
     Complex.mk s 0, Complex.mk (-s/2) (-1/2), Complex.mk (-s/2) (1/2)]

theorem turn_unitary (s : ℝ) (h : s^2 = 1/401) :
    star (turn s) * turn s = 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [turn,Matrix.mul_apply,Fin.sum_univ_two,star_eq_conjTranspose,
      conjTranspose_apply,Complex.star_def,Complex.mul_re,Complex.mul_im,Matrix.one_apply] <;>
    nlinarith only [h]

theorem had_unitary (s : ℝ) (h : s^2 = 1/2) :
    star (had s) * had s = 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [had,Matrix.mul_apply,Fin.sum_univ_two,star_eq_conjTranspose,
      conjTranspose_apply,Complex.star_def,Complex.mul_re,Complex.mul_im,Matrix.one_apply] <;>
    nlinarith only [h]

private theorem third_entry {α : Type} (a : α) (v : Fin 2 → α) :
    Matrix.vecCons a v (2 : Fin 3) = v 1 := rfl

theorem fourier_unitary (s : ℝ) (h : s^2 = 1/3) :
    star (fourier s) * fourier s = 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [fourier,third_entry,Matrix.mul_apply,Fin.sum_univ_three,star_eq_conjTranspose,
      conjTranspose_apply,Complex.star_def,Complex.mul_re,Complex.mul_im,Matrix.one_apply] <;>
    nlinarith only [h]

private theorem a_sq : (Real.sqrt (1/401))^2 = 1/401 := Real.sq_sqrt (by norm_num)
private theorem b_sq : (Real.sqrt (1/2))^2 = 1/2 := Real.sq_sqrt (by norm_num)
private theorem c_sq : (Real.sqrt (1/3))^2 = 1/3 := Real.sq_sqrt (by norm_num)

def U : Frame Physical.A :=
  ⟨turn (Real.sqrt (1/401)), Matrix.mem_unitaryGroup_iff'.mpr (turn_unitary _ a_sq)⟩

def H : Frame Physical.A :=
  ⟨had (Real.sqrt (1/2)), Matrix.mem_unitaryGroup_iff'.mpr (had_unitary _ b_sq)⟩

def W : Frame Physical.B :=
  ⟨fourier (Real.sqrt (1/3)), Matrix.mem_unitaryGroup_iff'.mpr (fourier_unitary _ c_sq)⟩

def basisQ : Setting := ⟨U,1⟩
def basisR : Setting := ⟨U * H,W⟩

theorem tilted : tilt U := by
  have e (s : ℝ) (h : s^2 = 1/401) (i j : Physical.A) :
      Complex.normSq (turn s i j) = if i = j then 400/401 else 1/401 := by
    fin_cases i <;> fin_cases j <;> norm_num [turn,Complex.normSq_apply] <;>
      nlinarith only [h]
  exact e _ a_sq

theorem flat_two (i j : Physical.A) : Complex.normSq ((H : Mat Physical.A) i j) = 1/2 := by
  have e (s : ℝ) (h : s^2 = 1/2) : Complex.normSq (had s i j) = 1/2 := by
    fin_cases i <;> fin_cases j <;> norm_num [had,Complex.normSq_apply] <;>
      nlinarith only [h]
  exact e _ b_sq

theorem flat_three (i j : Physical.B) : Complex.normSq ((W : Mat Physical.B) i j) = 1/3 := by
  have e (s : ℝ) (h : s^2 = 1/3) : Complex.normSq (fourier s i j) = 1/3 := by
    fin_cases i <;> fin_cases j <;> norm_num [fourier,Complex.normSq_apply] <;>
      nlinarith only [h]
  exact e _ c_sq

theorem complementary : paired basisQ basisR := by
  constructor
  · intro i j
    change Complex.normSq ((star (U : Mat Physical.A) *
      ((U : Mat Physical.A) * (H : Mat Physical.A))) i j) = _
    rw [← Matrix.mul_assoc,isometry,one_mul]
    simpa [Physical.A] using flat_two i j
  · intro i j
    simpa [basisQ,basisR,Physical.B] using flat_three i j

theorem second_overlap (i j : Physical.A) :
    Complex.normSq ((basisR.first : Mat Physical.A) i j) =
      if i = j then 441/802 else 361/802 := by
  have e (s t : ℝ) (h : (s*t)^2 = 1/802) :
      Complex.normSq ((turn s * had t) i j) =
        if i = j then 441/802 else 361/802 := by
    fin_cases i <;> fin_cases j <;>
      norm_num [turn,had,Complex.normSq_apply,Matrix.mul_apply,Fin.sum_univ_two,
        Complex.mul_re,Complex.mul_im] <;> nlinarith only [h]
  exact e (Real.sqrt (1/401)) (Real.sqrt (1/2))
    (by rw [mul_pow,a_sq,b_sq]; norm_num)

def other (i : Physical.A) (_ : Physical.B) : ℝ :=
  if i = 0 then 1243/7218 else 1163/7218

theorem both_tables :
    bornTable basisQ state = table ∧ bornTable basisR state = other := by
  refine ⟨readout tilted, ?_⟩
  funext i j
  have he (k : Physical.B) : Complex.normSq ((basisR.second : Mat Physical.B) k j) = 1/3 :=
    flat_three k j
  rw [observed,second_overlap,second_overlap,he,he]
  fin_cases i <;> norm_num [other]

theorem location :
    smallMean basisQ basisR state = 40/1203 ∧ largeMean basisQ basisR state = 133/401 := by
  have h0 : (2 : Fin 3) ≠ 0 := by decide
  have h1 : (2 : Fin 3) ≠ 1 := by decide
  rw [smallMean,largeMean,both_tables.1,both_tables.2]
  norm_num [mean,table,other,Fin.sum_univ_three,h0,h1]
  have hi : (40:ℝ)/1203 ≤ 133/401 := by norm_num
  rw [abs_of_pos (by norm_num : (0:ℝ)<133/401), abs_of_pos (by norm_num : (0:ℝ)<40/1203),
    min_eq_right hi, max_eq_left hi]
  exact ⟨rfl, rfl⟩

theorem example_strict :
    State state ∧ paired basisQ basisR ∧
    (∀ v, weights v ≠ 0 ↔ v = (0,0) ∨ v = (1,1)) ∧
    23/1203 < spectral (redA_psd normalized.1) + spectral (redB_psd normalized.1) -
      spectral normalized.1 - (measured (bornTable basisQ state) +
        measured (bornTable basisR state)) :=
  ⟨normalized, complementary, support, strict_bits tilted complementary⟩

end CQC.Cover.Support.Tilt
#print axioms CQC.Cover.Support.Tilt.turn_unitary
#print axioms CQC.Cover.Support.Tilt.had_unitary
#print axioms CQC.Cover.Support.Tilt.fourier_unitary
#print axioms CQC.Cover.Support.Tilt.tilted
#print axioms CQC.Cover.Support.Tilt.flat_two
#print axioms CQC.Cover.Support.Tilt.flat_three
#print axioms CQC.Cover.Support.Tilt.complementary
#print axioms CQC.Cover.Support.Tilt.second_overlap
#print axioms CQC.Cover.Support.Tilt.both_tables
#print axioms CQC.Cover.Support.Tilt.location
#print axioms CQC.Cover.Support.Tilt.example_strict

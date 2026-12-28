import CQC.TiltRatio
import CQC.CoverBoundary
import CQC.PlaneCost
import Mathlib.Tactic.FinCases

/-! Read binary measurement outcome tables, including zero-mass columns.
For the numerical example this file starts at the two joint tables and
the three spectra. Entries and entropy values use the definitions of
the full complementary-correlations development. -/
open Finset CQC.Entropy CQC.Cover CQC.Hidden
open Real
noncomputable section
namespace CQC.Tilt
set_option maxHeartbeats 3500000
set_option maxRecDepth 16384

def term (p : ℝ) := -p*log p

theorem term_mul (x y : ℝ) : term (x*y) = x*term y+y*term x := by
  by_cases hx : x=0
  · simp [hx,term]
  by_cases hy : y=0
  · simp [hy,term]
  unfold term
  rw [log_mul hx hy]
  ring

theorem term_sum (t : ℝ) : term t+term (1-t) = bin t := by
  unfold term bin
  ring

theorem bin_symm (p : ℝ) : bin (1-p) = bin p := by
  rw [bin,sub_sub_cancel,bin]
  ring

theorem atom (d t : ℝ) : term (d*t)+term (d*(1-t))-term d = d*bin t := by
  rw [term_mul,term_mul,← term_sum]
  ring

theorem info_columns (P : Boundary.Table) (d t : Fin 3 → ℝ)
    (hd : d 0 + d 1 + d 2=1)
    (hu : ∀ i, P 0 i=d i*t i) (hv : ∀ i, P 1 i=d i*(1-t i)) :
    information P = bin (d 0*t 0+d 1*t 1+d 2*t 2) -
      (d 0*bin (t 0)+d 1*bin (t 1)+d 2*bin (t 2)) := by
  have f : firstMarg P 0 = d 0*t 0+d 1*t 1+d 2*t 2 := by
    simp only [firstMarg,Fin.sum_univ_three,hu]
  have g : firstMarg P 1 = 1-(d 0*t 0+d 1*t 1+d 2*t 2) := by
    simp only [firstMarg,Fin.sum_univ_three,hv]
    linarith only [hd]
  have r (i) : secondMarg P i = d i := by
    simp only [secondMarg,Fin.sum_univ_two,hu,hv]
    ring
  have e (v : Fin 2 → ℝ) : entropy v = term (v 0)+term (v 1) := by
    rw [entropy,Fin.sum_univ_two]
    unfold term
    ring
  have w (v : Fin 3 → ℝ) : entropy v = term (v 0)+term (v 1)+term (v 2) := by
    rw [entropy,Fin.sum_univ_three]
    unfold term
    ring
  rw [information,e,f,g,term_sum,w,Fin.sum_univ_two,w,w]
  simp only [r,hu,hv]
  linarith only [atom (d 0) (t 0),atom (d 1) (t 1),atom (d 2) (t 2)]

theorem bin_signal (z : ℝ) : bin ((1+z)/2) = log 2 - energy (z^2)/2 := by
  have h : CQC.MomentLift.g |z| = CQC.MomentLift.g z := by
    rcases le_total 0 z with hz|hz
    · rw [abs_of_nonneg hz]
    rw [abs_of_nonpos hz,Plane.g_neg]
  rw [energy,Real.sqrt_sq_eq_abs,h,← term_sum,show 1-(1+z)/2=(1/2)*(1-z) by ring,
    show (1+z)/2=(1/2)*(1+z) by ring,term_mul,term_mul]
  unfold term CQC.MomentLift.g
  rw [one_div,Real.log_inv]
  ring

def first : Boundary.Table :=
  ![![1183/1700,3/1700,0],![7/1700,507/1700,0]]

def second : Boundary.Table :=
  ![![577/2550,388/2550,388/2550],![273/2550,462/2550,462/2550]]

def eigA : Fin 2 → ℝ := ![7/10,3/10]
def eigB : Fin 3 → ℝ := ![7/10,3/10,0]
def eigAB : Fin 6 → ℝ := ![3/4,1/4,0,0,0,0]

private theorem slot3 (a b c : ℝ) : (![a,b,c] : Fin 3 → ℝ) 2 = c := rfl
private theorem slot4 (a b c d : ℝ) : (![a,b,c,d] : Fin 4 → ℝ) 2 = c := rfl
private theorem slot5 (a b c d e : ℝ) : (![a,b,c,d,e] : Fin 5 → ℝ) 2 = c := rfl
private theorem slot6 (a b c d e f : ℝ) : (![a,b,c,d,e,f] : Fin 6 → ℝ) 2 = c := rfl

attribute [local simp] slot3 slot4 slot5 slot6

theorem q_table : information first = IQ := by
  rw [info_columns first ![7/10,3/10,0] ![169/170,1/170,0]
    (by norm_num) (by intro i; fin_cases i <;> norm_num [first])
    (by intro i; fin_cases i <;> norm_num [first])]
  have e : bin (169/170) = bin (1/170) := by
    rw [show (169:ℝ)/170=1-1/170 by norm_num,bin_symm]
  norm_num [IQ,e]
  all_goals ring

theorem r_table : information second = IR := by
  rw [info_columns second ![1/3,1/3,1/3] ![577/850,388/850,388/850]
    (by norm_num) (by intro i; fin_cases i <;> norm_num [second])
    (by intro i; fin_cases i <;> norm_num [second])]
  norm_num [IR]
  all_goals ring

theorem spectra : entropy eigA + entropy eigB - entropy eigAB = quantum := by
  simp only [entropy,Fin.sum_univ_succ]
  norm_num [quantum,eigA,eigB,eigAB,bin]
  ring

theorem table_gap : Boundary.gap eigAB eigA eigB first second = gap/log 2 := by
  unfold Boundary.gap bits mutualBits
  rw [q_table,r_table,← add_div,← sub_div,spectra,gap]
  ring

theorem strict_gap :
    (8680:ℝ)/100000 < Boundary.gap eigAB eigA eigB first second ∧
    Boundary.gap eigAB eigA eigB first second < (8681:ℝ)/100000 := by
  rw [table_gap]
  exact gap_bits

#print axioms info_columns
#print axioms bin_signal
#print axioms q_table
#print axioms r_table
#print axioms spectra
#print axioms table_gap
#print axioms strict_gap
end CQC.Tilt
